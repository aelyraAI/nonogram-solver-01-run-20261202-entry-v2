// nonogram-solver-01: exact line propagation + probing + search, with a
// row-repair local search for the sparsest puzzles.
//
// Reads every instance under MAKEFUN_INPUT_DIR (default /input): <id>/puzzle.txt
// holds "<width> <height>", then the block lengths of every row, top to bottom,
// then of every column, left to right ("0" for an empty line). Writes
// MAKEFUN_OUTPUT_DIR (default /output)/<id>/solution.txt: one line a row, top
// to bottom, '#' for a filled cell and '.' for an empty one.
//
// Method: each line is analysed exactly with a small automaton DP (forward and
// backward reachability over block placements), which yields every cell that
// all consistent completions of the line agree on, or reports a contradiction.
// Rows and columns propagate each other's deductions to a fixed point; probing
// (every open cell tried both ways, contradictions and agreements harvested)
// and depth-first branching take over from there. The drawn puzzles at the big
// end are so weakly clued that propagation barely bites, so a second engine —
// repair by re-patterning whole rows and columns against a badness score —
// works those, and whichever engine runs second gets the rest of the budget.
// A puzzle that exhausts its budget is answered with its propagated partial
// grid (unknowns as '.'), which is well-formed but earns nothing.
//
// Deterministic by construction: no clock, no randomness, no environment
// influence on the answers. Every limit is a count of work (line analyses,
// search nodes, repair steps), never a time, so two runs on the same set
// write the same bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets. The unit is one line analysis (one analyseLine call); a
// search-node cap is a second, coarser guard, and a probing trial has its
// own smaller cap so one uninformative cell cannot eat the puzzle's share.
// Calibrated on the practice set with a wide margin; they exist only to
// bound the worst case inside the set's wall, and a puzzle that exhausts
// its budget falls back to its propagated partial grid rather than
// overrunning.
const WORK_PER_PUZZLE = 1200000;
const WORK_TOTAL = 3600000;
const NODE_BUDGET_PER_PUZZLE = 20000;
const TRIAL_WORK_CAP = 5000;

// Thrown the moment the work counters pass the active cap; caught at the
// puzzle boundary (a fallback) or at a probing trial (no information).
const WORK_OUT = new Error('work budget out');

const DEBUG = process.env.MAKEFUN_DEBUG === '1';

// ---------------------------------------------------------------------------
// Parsing and printing

/** puzzle.txt's text -> {W, H, rows, cols} (rows/cols: arrays of clue arrays). */
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (s) => {
    const t = s.trim();
    return t === '' || t === '0' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < H; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < W; x++) cols.push(clue(lines[1 + H + x]));
  return { W, H, rows, cols };
}

/** A grid (Int8Array of UNKNOWN/FILLED/EMPTY) as solution.txt text. */
function gridText(P, grid) {
  const out = [];
  for (let y = 0; y < P.H; y++) {
    let row = '';
    for (let x = 0; x < P.W; x++) row += grid[y * P.W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Exact line analysis.
//
// A line of length L with clue blocks b[0..k) is read as a walk over states
// (j, t): "about to place block j, with t of its cells already laid in a row",
// t in 0..b[j]; one further state, DONE, means every block is placed. A cell
// steps the walk: a filled step (j, t) -> (j, t+1) needs t < b[j]; an empty
// step keeps (j, 0), or closes a finished block, (j, b[j]) -> (j+1, 0) (DONE
// when j+1 = k), or keeps DONE. Fixed cells forbid the step they contradict.
// F[i][s]: state s reachable after i cells; B[i][s]: from state s at cell i
// the rest of the line can still be completed (accepting at i = L: DONE, or
// the last block exactly finished). A cell can be filled iff some walk
// through F and B takes a filled step over it, empty iff some walk takes an
// empty step; neither means the line contradicts its clue, exactly one means
// the cell is forced.

let dpF = new Uint8Array(0);
let dpB = new Uint8Array(0);
let workUsed = 0; // analyseLine calls so far: the unit every budget counts
let workSoftCap = Infinity; // active cap: a trial's, inside probing
let workHardCap = Infinity; // the current puzzle's cap

/**
 * Merge every completion of one line consistent with its current cells.
 * cells[0..L): UNKNOWN/FILLED/EMPTY; out[0..L) receives the merged values.
 * Returns false when no completion fits (a contradiction).
 */
function analyseLine(cells, L, clue, out) {
  workUsed++;
  if (workUsed > workSoftCap) throw WORK_OUT;
  if (DEBUG && workUsed % 10000 === 0) console.error('  line analyses: ' + workUsed);
  const k = clue.length;
  // State index of (j, t) is off[j] + t; off[k] is DONE's index.
  const off = new Int32Array(k + 1);
  let S = 0;
  for (let j = 0; j < k; j++) {
    off[j] = S;
    S += clue[j] + 1;
  }
  off[k] = S;
  S += 1;
  const DONE = S - 1;
  const need = (L + 1) * S;
  if (dpF.length < need) {
    dpF = new Uint8Array(need);
    dpB = new Uint8Array(need);
  }
  const F = dpF;
  const B = dpB;
  F.fill(0, 0, need);
  B.fill(0, 0, need);

  // Forward reachability.
  F[off[0]] = 1;
  for (let i = 0; i < L; i++) {
    const v = cells[i];
    const base = i * S;
    const next = (i + 1) * S;
    if (v !== FILLED) {
      for (let j = 0; j < k; j++) {
        if (F[base + off[j]] === 1) F[next + off[j]] = 1;
        if (F[base + off[j] + clue[j]] === 1) F[next + off[j + 1]] = 1;
      }
      if (F[base + DONE] === 1) F[next + DONE] = 1;
    }
    if (v !== EMPTY) {
      for (let j = 0; j < k; j++) {
        const o = off[j];
        const len = clue[j];
        for (let t = 0; t < len; t++) {
          if (F[base + o + t] === 1) F[next + o + t + 1] = 1;
        }
      }
    }
  }
  const endBase = L * S;
  const lastFits = F[endBase + DONE] === 1 || (k > 0 && F[endBase + off[k - 1] + clue[k - 1]] === 1);
  if (!lastFits) return false;

  // Backward reachability.
  B[endBase + DONE] = 1;
  if (k > 0) B[endBase + off[k - 1] + clue[k - 1]] = 1;
  for (let i = L - 1; i >= 0; i--) {
    const v = cells[i];
    const base = i * S;
    const next = (i + 1) * S;
    if (v !== FILLED) {
      for (let j = 0; j < k; j++) {
        if (B[next + off[j]] === 1) B[base + off[j]] = 1;
        if (B[next + off[j + 1]] === 1) B[base + off[j] + clue[j]] = 1;
      }
      if (B[next + DONE] === 1) B[base + DONE] = 1;
    }
    if (v !== EMPTY) {
      for (let j = 0; j < k; j++) {
        const o = off[j];
        const len = clue[j];
        for (let t = 0; t < len; t++) {
          if (B[next + o + t + 1] === 1) B[base + o + t] = 1;
        }
      }
    }
  }

  // Merge: a cell takes the value some complete walk gives it; both values
  // possible leaves it UNKNOWN, exactly one forces it, none contradicts.
  for (let i = 0; i < L; i++) {
    const v = cells[i];
    const base = i * S;
    const next = (i + 1) * S;
    let canFill = false;
    let canEmpty = false;
    if (v !== EMPTY) {
      for (let j = 0; j < k && !canFill; j++) {
        const o = off[j];
        const len = clue[j];
        for (let t = 0; t < len; t++) {
          if (F[base + o + t] === 1 && B[next + o + t + 1] === 1) {
            canFill = true;
            break;
          }
        }
      }
    }
    if (v !== FILLED) {
      if (F[base + DONE] === 1 && B[next + DONE] === 1) canEmpty = true;
      for (let j = 0; j < k && !canEmpty; j++) {
        if (F[base + off[j]] === 1 && B[next + off[j]] === 1) canEmpty = true;
        else if (F[base + off[j] + clue[j]] === 1 && B[next + off[j + 1]] === 1) canEmpty = true;
      }
    }
    if (!canFill && !canEmpty) return false;
    out[i] = canFill && canEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation to a fixed point.

/**
 * Apply line deductions until no dirty line moves. dirtyR/dirtyC flag the
 * lines to (re)check; setting a cell flags its row and column. Mutates grid.
 * Returns 'solved' | 'stuck' | 'contradiction'.
 */
function propagate(P, grid, dirtyR, dirtyC, line, out) {
  const { W, H, rows, cols } = P;
  for (;;) {
    let progressed = false;
    for (let y = 0; y < H; y++) {
      if (!dirtyR[y]) continue;
      dirtyR[y] = 0;
      progressed = true;
      for (let x = 0; x < W; x++) line[x] = grid[y * W + x];
      if (!analyseLine(line, W, rows[y], out)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (out[x] !== line[x]) {
          if (line[x] !== UNKNOWN) return 'contradiction'; // a set cell never moves; safety net
          grid[y * W + x] = out[x];
          dirtyC[x] = 1;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!dirtyC[x]) continue;
      dirtyC[x] = 0;
      progressed = true;
      for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
      if (!analyseLine(line, H, cols[x], out)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (out[y] !== line[y]) {
          if (line[y] !== UNKNOWN) return 'contradiction';
          grid[y * W + x] = out[y];
          dirtyR[y] = 1;
        }
      }
    }
    if (!progressed) break;
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

// ---------------------------------------------------------------------------
// Probing (singleton consistency): the deduction plain line propagation
// cannot make on these puzzles, whose clues leave most cells open.

// Set one cell's consequences loose: propagate a grid from that cell only.
function propagateCell(P, grid, cell, line, out) {
  const dr = new Uint8Array(P.H);
  const dc = new Uint8Array(P.W);
  dr[(cell / P.W) | 0] = 1;
  dc[cell % P.W] = 1;
  return propagate(P, grid, dr, dc, line, out);
}

/**
 * One probing trial: a copy of grid with cell set to value, propagated.
 * {status, grid}, or null when the trial spent its whole work cap without
 * concluding — nothing may be inferred from such a trial. Throws WORK_OUT
 * only when the puzzle's own hard cap is the one that ran out.
 */
function trial(P, grid, cell, value, line, out) {
  const g = grid.slice();
  g[cell] = value;
  const savedCap = workSoftCap;
  workSoftCap = Math.min(savedCap, workUsed + TRIAL_WORK_CAP);
  try {
    const status = propagateCell(P, g, cell, line, out);
    return { status, grid: g };
  } catch (e) {
    if (workUsed > workHardCap) throw e;
    return null;
  } finally {
    workSoftCap = savedCap;
  }
}

/**
 * Probe a grid sitting at a propagation fixed point: every unknown cell is
 * tried both ways on copies. A value whose trial contradicts is ruled out
 * (the other is set), a trial that solves settles the puzzle, and a cell
 * both surviving trials settle the same way is set as well. Passes repeat
 * until one moves nothing. Returns 'solved' | 'stuck' | 'contradiction'.
 * Mutates grid.
 */
function probe(P, grid, line, out) {
  for (;;) {
    let changed = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(P, grid, cell, FILLED, line, out);
      if (a && a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      if (a && a.status === 'contradiction') {
        grid[cell] = EMPTY;
        const st = propagateCell(P, grid, cell, line, out);
        if (st !== 'stuck') return st;
        changed = true;
        continue;
      }
      const b = trial(P, grid, cell, EMPTY, line, out);
      if (b && b.status === 'solved') {
        grid.set(b.grid);
        return 'solved';
      }
      if (b && b.status === 'contradiction') {
        grid[cell] = FILLED;
        const st = propagateCell(P, grid, cell, line, out);
        if (st !== 'stuck') return st;
        changed = true;
        continue;
      }
      if (a && b) {
        // Both values survive this cell: whatever both propagated trials
        // settled the same way holds in every solution through here.
        const dr = new Uint8Array(P.H);
        const dc = new Uint8Array(P.W);
        let merged = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            dr[(i / P.W) | 0] = 1;
            dc[i % P.W] = 1;
            merged = true;
          }
        }
        if (merged) {
          const st = propagate(P, grid, dr, dc, line, out);
          if (st !== 'stuck') return st;
          changed = true;
        }
      }
    }
    if (!changed) return 'stuck';
  }
}

// ---------------------------------------------------------------------------
// Repair by row re-patterning: a second engine for puzzles where propagation
// and probing stall with nearly every cell open (the big end of the draw,
// whose clues are too weak to bite). The grid always keeps every row exactly
// on its clue; the score is the columns' total badness (below). A row is
// re-patterned by a min-cost DP over its clue automaton, each cell costing
// the badness its column would have with that value, so an accepted
// re-pattern strictly lowers the total badness and the sweeps must settle.
// A tiny seeded bias steers which improving pattern is picked, and a stall
// restarts from a differently biased initial grid; every step is counted as
// work, and the whole engine is deterministic (fixed seed sequence).

/** A column's badness: how far its run profile is from its clue. */
function colBadness(cells, clue) {
  let bad = 0;
  let j = 0; // clue blocks accounted for
  let run = 0;
  for (let i = 0; i <= cells.length; i++) {
    const filled = i < cells.length && cells[i] === FILLED;
    if (filled) {
      run++;
    } else if (run > 0) {
      bad += j < clue.length ? Math.abs(run - clue[j]) : run;
      j++;
      run = 0;
    }
  }
  for (; j < clue.length; j++) bad += clue[j];
  return bad;
}

/**
 * The cheapest pattern of one row: a min-cost walk over the (j, t) block
 * automaton, cell x costing costF[x] filled or costE[x] empty. Returns the
 * pattern as an Int8Array of FILLED/EMPTY, or null if every pattern costs
 * at least INF (a fixed cell forbids them all — impossible for sound fixed
 * cells, kept as a guard).
 */
const INF = 1e9;
function bestRowPattern(clue, L, costF, costE) {
  const k = clue.length;
  const off = new Int32Array(k + 1);
  let S = 0;
  for (let j = 0; j < k; j++) {
    off[j] = S;
    S += clue[j] + 1;
  }
  off[k] = S;
  S += 1;
  const DONE = S - 1;
  let dp = new Float64Array(S).fill(INF);
  let ndp = new Float64Array(S);
  const parent = new Int32Array((L + 1) * S).fill(-1);
  const via = new Int8Array((L + 1) * S);
  dp[off[0]] = 0;
  for (let i = 0; i < L; i++) {
    ndp.fill(INF);
    const base = (i + 1) * S;
    for (let j = 0; j < k; j++) {
      const o = off[j];
      const len = clue[j];
      for (let t = 0; t <= len; t++) {
        const cur = dp[o + t];
        if (cur >= INF) continue;
        if (t === 0 && cur + costE[i] < ndp[o]) {
          ndp[o] = cur + costE[i];
          parent[base + o] = o + t;
          via[base + o] = EMPTY;
        }
        if (t === len && cur + costE[i] < ndp[off[j + 1]]) {
          ndp[off[j + 1]] = cur + costE[i];
          parent[base + off[j + 1]] = o + t;
          via[base + off[j + 1]] = EMPTY;
        }
        if (t < len && cur + costF[i] < ndp[o + t + 1]) {
          ndp[o + t + 1] = cur + costF[i];
          parent[base + o + t + 1] = o + t;
          via[base + o + t + 1] = FILLED;
        }
      }
    }
    if (dp[DONE] < INF && dp[DONE] + costE[i] < ndp[DONE]) {
      ndp[DONE] = dp[DONE] + costE[i];
      parent[base + DONE] = DONE;
      via[base + DONE] = EMPTY;
    }
    const tmp = dp;
    dp = ndp;
    ndp = tmp;
  }
  let end = DONE;
  if (k > 0 && dp[off[k - 1] + clue[k - 1]] < dp[end]) end = off[k - 1] + clue[k - 1];
  if (dp[end] >= INF) return null;
  const pattern = new Int8Array(L);
  let s = end;
  for (let i = L; i >= 1; i--) {
    pattern[i - 1] = via[i * S + s];
    s = parent[i * S + s];
  }
  return pattern;
}

/** A deterministic PRNG (mulberry32) so restarts differ but runs agree. */
function rng32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** Sum of colBadness over all columns of a grid. */
function colBadnessSum(P, grid) {
  const cells = new Int8Array(P.H);
  let total = 0;
  for (let x = 0; x < P.W; x++) {
    for (let y = 0; y < P.H; y++) cells[y] = grid[y * P.W + x];
    total += colBadness(cells, P.cols[x]);
  }
  return total;
}

/** Sum of colBadness over all rows of a grid. */
function rowBadnessSum(P, grid) {
  let total = 0;
  for (let y = 0; y < P.H; y++) total += colBadness(grid.subarray(y * P.W, (y + 1) * P.W), P.rows[y]);
  return total;
}

/** A grid transposed: out[x * H + y] = grid[y * W + x]. */
function transposeGrid(grid, W, H) {
  const out = new Int8Array(W * H);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) out[x * H + y] = grid[y * W + x];
  }
  return out;
}

/**
 * One re-patterning pass: every line (kept exactly on lineClues) is given
 * its cheapest pattern against the cross lines' current badness, a pattern
 * being accepted only when it strictly lowers that line's share of the
 * total. Returns whether any line changed.
 */
function repatternPass(W, H, lineClues, crossClues, grid, fixed, biasF, biasE) {
  const crossCells = new Int8Array(H);
  const costF = new Float64Array(W);
  const costE = new Float64Array(W);
  let changed = false;
  for (let y = 0; y < H; y++) {
    let curCost = 0;
    for (let x = 0; x < W; x++) {
      for (let yy = 0; yy < H; yy++) crossCells[yy] = grid[yy * W + x];
      const here = grid[y * W + x];
      crossCells[y] = FILLED;
      const badF = colBadness(crossCells, crossClues[x]);
      crossCells[y] = EMPTY;
      const badE = colBadness(crossCells, crossClues[x]);
      curCost += here === FILLED ? badF : badE;
      const f = fixed[y * W + x];
      costF[x] = (f === EMPTY ? INF : badF) + biasF[y * W + x];
      costE[x] = (f === FILLED ? INF : badE) + biasE[y * W + x];
    }
    workUsed += Math.ceil((2 * W * H) / 64); // repair steps are far cheaper than a line analysis
    if (workUsed > workSoftCap) throw WORK_OUT;
    const pat = bestRowPattern(lineClues[y], W, costF, costE);
    if (!pat) continue;
    let newCost = 0;
    for (let x = 0; x < W; x++) {
      newCost += pat[x] === FILLED ? costF[x] - biasF[y * W + x] : costE[x] - biasE[y * W + x];
    }
    if (newCost < curCost) {
      grid.set(pat, y * W);
      changed = true;
    }
  }
  return changed;
}

/**
 * Repair a puzzle whose `fixed` cells (sound deductions, UNKNOWN elsewhere)
 * must be respected: start from a grid with every row on its clue, then
 * alternate row passes (rows stay valid, column badness falls) and column
 * passes (the transpose: columns stay valid, row badness falls) until both
 * badness sums are 0 or the rounds stop improving, and restart from a
 * differently biased start. Returns a full solution grid, or null when the
 * work cap or the restart cap runs out first.
 */
function repairRows(P, fixed) {
  const { W, H, rows, cols } = P;
  const costF = new Float64Array(W);
  const costE = new Float64Array(W);
  for (let restart = 0; restart < 16; restart++) {
    const rand = rng32(0x9e3779b9 ^ (restart * 7919) ^ (W * 131 + H));
    const biasF = new Float64Array(W * H);
    const biasE = new Float64Array(W * H);
    const biasFt = new Float64Array(W * H);
    const biasEt = new Float64Array(W * H);
    for (let i = 0; i < W * H; i++) {
      biasF[i] = rand() * 0.45;
      biasE[i] = rand() * 0.45;
    }
    for (let i = 0; i < W * H; i++) {
      biasFt[i] = rand() * 0.45;
      biasEt[i] = rand() * 0.45;
    }
    const grid = new Int8Array(W * H);
    let ok = true;
    for (let y = 0; y < H && ok; y++) {
      for (let x = 0; x < W; x++) {
        const f = fixed[y * W + x];
        costF[x] = (f === EMPTY ? INF : 0) + biasF[y * W + x];
        costE[x] = (f === FILLED ? INF : 0) + biasE[y * W + x];
      }
      const pat = bestRowPattern(rows[y], W, costF, costE);
      if (!pat) {
        ok = false;
        break;
      }
      grid.set(pat, y * W);
    }
    if (!ok) return null;
    let best = colBadnessSum(P, grid);
    if (best === 0) return grid;
    let stale = 0;
    for (let round = 0; round < 60 && stale < 3; round++) {
      const changedR = repatternPass(W, H, rows, cols, grid, fixed, biasF, biasE);
      if (colBadnessSum(P, grid) === 0) return grid;
      const gridT = transposeGrid(grid, W, H);
      const fixedT = transposeGrid(fixed, W, H);
      const changedC = repatternPass(H, W, cols, rows, gridT, fixedT, biasFt, biasEt);
      grid.set(transposeGrid(gridT, H, W));
      const total = colBadnessSum(P, grid) + rowBadnessSum(P, grid);
      if (DEBUG) console.error('  repair restart ' + restart + ' round ' + round + ': totalBad ' + total);
      if (total === 0) return grid;
      if (total < best) {
        best = total;
        stale = 0;
      } else {
        stale++;
      }
      if (!changedR && !changedC) break;
    }
  }
  return null;
}

// ---------------------------------------------------------------------------
// Depth-first search over propagation and probing.

/** The first unknown cell of the line (row or column) with fewest unknowns. */
function branchCell(P, grid) {
  const { W, H } = P;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

/**
 * Search from a grid whose lines outside dirtyR/dirtyC are already at a
 * fixed point. Returns a solved grid, or null on contradiction / budget out.
 * budget.nodes is spent one per branched cell.
 */
function search(P, grid, dirtyR, dirtyC, line, out, budget) {
  let status = propagate(P, grid, dirtyR, dirtyC, line, out);
  if (status === 'contradiction') return null;
  if (status === 'solved') return grid;
  status = probe(P, grid, line, out);
  if (status === 'contradiction') return null;
  if (status === 'solved') return grid;
  if (budget.nodes <= 0) return null;
  budget.nodes--;
  if (DEBUG && budget.nodes % 500 === 0) console.error('  search: ' + budget.nodes + ' nodes left, work ' + workUsed);
  const cell = branchCell(P, grid);
  const cy = (cell / P.W) | 0;
  const cx = cell % P.W;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const dr = new Uint8Array(P.H);
    const dc = new Uint8Array(P.W);
    dr[cy] = 1;
    dc[cx] = 1;
    const r = search(P, g, dr, dc, line, out, budget);
    if (r) return r;
    if (budget.nodes <= 0) return null;
  }
  return null;
}

/**
 * One puzzle's grid: the search's solution, or — should the work budget run
 * out first — the propagated partial grid (unknowns print as '.'), which is
 * still a well-formed answer for the instance.
 */
function solvePuzzle(P, budget) {
  const maxSide = Math.max(P.W, P.H);
  const line = new Int8Array(maxSide);
  const out = new Int8Array(maxSide);
  const grid = new Int8Array(P.W * P.H);
  workHardCap = workUsed + budget.work;
  workSoftCap = workHardCap;
  try {
    const rootStatus = propagate(P, grid, new Uint8Array(P.H).fill(1), new Uint8Array(P.W).fill(1), line, out);
    if (DEBUG) {
      let unknown = 0;
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
      console.error('  root propagate: ' + rootStatus + ', ' + unknown + ' unknown cells');
    }
    if (rootStatus === 'solved') return grid;
    if (rootStatus === 'contradiction') return grid; // unreachable: a solution always exists
    const partial = grid.slice(); // the search mutates grid; keep the clean partial
    // Two engines, in an order set by size: propagation + probing + branching
    // is decisive while it can bite, but on the big sparse puzzles it stalls
    // with nearly every cell open, where row re-patterning repair is the
    // stronger tool; whichever runs second gets the rest of the budget.
    const big = P.W * P.H >= 2500;
    const trySearch = () => {
      workSoftCap = Math.min(workHardCap, workUsed + 250000);
      try {
        return search(P, grid, new Uint8Array(P.H), new Uint8Array(P.W), line, out, budget);
      } catch (e) {
        if (e !== WORK_OUT) throw e;
        return null;
      }
    };
    const tryRepair = () => {
      workSoftCap = Math.min(workHardCap, workUsed + 500000);
      try {
        return repairRows(P, partial);
      } catch (e) {
        if (e !== WORK_OUT) throw e;
        return null;
      }
    };
    const solved = big ? (tryRepair() ?? trySearch()) : (trySearch() ?? tryRepair());
    return solved ?? partial;
  } catch (e) {
    if (e !== WORK_OUT) throw e;
    // Work budget spent: the plain propagated grid is the fallback answer.
    workSoftCap = Infinity;
    workHardCap = Infinity;
    const partial = new Int8Array(P.W * P.H);
    propagate(P, partial, new Uint8Array(P.H).fill(1), new Uint8Array(P.W).fill(1), line, out);
    return partial;
  } finally {
    workSoftCap = Infinity;
    workHardCap = Infinity;
  }
}

// ---------------------------------------------------------------------------
// The run: every instance in the input dir, in sorted order.

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let totalLeft = WORK_TOTAL;
for (const id of readdirSync(INPUT_DIR).sort()) {
  let P = null;
  let grid = null;
  try {
    P = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
    const budget = { work: Math.min(WORK_PER_PUZZLE, totalLeft), nodes: NODE_BUDGET_PER_PUZZLE };
    const workBefore = workUsed;
    grid = solvePuzzle(P, budget);
    totalLeft -= workUsed - workBefore;
    if (DEBUG) console.error(id + ': ' + P.W + 'x' + P.H + ', work ' + (workUsed - workBefore) + ', nodes spent ' + (NODE_BUDGET_PER_PUZZLE - budget.nodes));
  } catch {
    grid = null; // answered below with an empty grid of the puzzle's own size when known
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  if (P && grid) {
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(P, grid));
  } else if (P) {
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(P, new Int8Array(P.W * P.H)));
  }
}
