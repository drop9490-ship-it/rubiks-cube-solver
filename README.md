# rubiks-cube-solver

[![make.fun · rubiks-cube-solver-01-run-20261129](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/drop9490-ship-it/rubiks-cube-solver/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/drop9490-ship-it/rubiks-cube-solver/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)

A Rubik's Cube solver built for make.fun's [Build the best Rubik's Cube solver, 29 November 2026](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129) bounty ($175 in USDC).

An original implementation of Kociemba's two-phase algorithm: cubie model with
twist/flip/slice coordinates in phase 1 and corner/edge permutation coordinates
in phase 2, pruning tables built at runtime by BFS, and IDA\* search. The
search core is compiled to WebAssembly (our own Rust code in `solver/`, same
tables and search as the JS version) for speed, with an extra joint
twist×flip pruning table. Every cube is solved in 6 views (3 axis pairs × 2
flips) and with NISS (the inverse cube is solved too, its solution mapped
back). v4 adds a pre-move stage: short pre-moves (length ≤ 3) are screened
across all 6 views by the phase-1 bound, and the best few get a real solve —
a pre-move can unlock a much better G1 entry point, and the combined move
sequence is simplified (same-face joins merge or cancel). The driver first
finds a solution for every cube, then keeps searching for shorter solutions
under a deterministic node budget (nodes counted, never the clock), so two
runs produce byte-identical output.

Practice set: **727,974** (house baseline two-phase 1.0.0: 565,000), average
solution 18.3 moves. Runtime ~18 s for a set of 10 cubes in this VM
(~41 s on the grader's slower CPU), inside the 60 s wall.

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/cube.txt` (54-letter Kociemba facelet strings) and writes
`/output/<id>/solution.txt` (moves separated by spaces) for each cube.
Node 22, no dependencies, no network.
