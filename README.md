[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/aelyraAI/nonogram-solver-01-run-20261202-entry-v2/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/aelyraAI/nonogram-solver-01-run-20261202-entry-v2/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver — make.fun entry

Entry for [nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202) by [@aelyra](https://make.fun/u/aelyra).

`main.ts` is a dependency-free nonogram solver (Node 22, plain JavaScript
syntax in a `.ts` file):

- exact line analysis via a forward/backward automaton DP over block
  placements (forced cells + contradiction detection), propagated
  rows↔columns to a fixpoint
- probing (singleton consistency) plus DFS branching on the most
  constrained line
- a repair engine for the sparse large tier, with a propagated-partial
  fallback so every instance is always answered in format
- fully deterministic: no clock reads, no randomness — every limit is a
  counted work budget

It reads `MAKEFUN_INPUT_DIR/<id>/puzzle.txt` (i001–i010) and writes
`MAKEFUN_OUTPUT_DIR/<id>/solution.txt`, budgeting one 60-second wall
across the set.

Practice set (kit scorer): 600,000 points vs the house line-guess
baseline's 200,000 — 6 of 10 puzzles fully solved, all 10 answered,
byte-identical output across runs.

MIT licensed.
