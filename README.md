# A snake of length 191 in the 9-cube, in Lean 4

A *snake* in a graph is an induced path. The snake-in-the-box problem asks for the longest snake
in the `n`-dimensional hypercube `Q_n`. The answer is known only for `n ≤ 8`. For `n = 9` the
record was 190 (Wynn, 2012) until Orland, Fagan, Tarquini, Passaro, Manko, Heyes, Gruen, Butbaia,
Tan and Gukov found snakes of length 191
([arXiv:2607.15270](https://arxiv.org/abs/2607.15270), 2026).

This repository proves, with the definitions of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Wikipedia/SnakeInTheBox.lean`):

- `SnakeInBox.snake_dim_nine_ge_191`: `191 ≤ LongestSnakeInTheBox 9`;
- `SnakeInBox.snake_dim_nine_lower_bound`: `190 ≤ LongestSnakeInTheBox 9`, the Formal Conjectures
  statement, copied verbatim.

## The witness

The snake is the first record snake in `record_snakes.csv` from the paper's data repository,
[Math-AI-Caltech/Snake-in-the-Box](https://github.com/Math-AI-Caltech/Snake-in-the-Box). Its 192
vertices are listed in `Snake9/Proof.lean` as 9-bit masks; the vertex `k` of `Q_9` is the set of
positions of the 1-bits of `k`. Its transition sequence (the coordinate flipped at each step) is

```
0 4 1 0 3 2 1 0 4 1 3 0 6 3 1 2 7 3 0 4 1 0 2 3 1 0 4 1 3 8 4 1 0 4 3 1 2 4 0 1 4 6 2 4 0 1 3 2 1 8
3 0 1 2 3 1 4 0 3 1 2 3 0 8 7 0 3 2 1 3 4 0 1 3 2 1 0 6 2 1 3 2 0 1 4 2 3 1 2 8 4 2 3 1 0 2 5 1 2 3
1 0 4 2 8 4 1 0 4 2 1 3 4 0 1 4 6 3 1 4 0 1 3 2 0 1 4 0 3 7 8 3 0 4 1 0 3 2 1 0 4 1 3 0 8 1 4 0 1 3
2 4 6 2 1 3 2 4 1 0 2 3 1 2 8 0 1 2 3 1 0 4 3 1 2 3 0 7 6 0 3 2 1 3 0 4 1 3 2 1 0
```

## The proof

All in `Snake9/Proof.lean`:

1. `adj_iff`: two bitmask vertices are adjacent in `Hypercube 9` exactly when the masks differ in
   one bit (`V_symmDiff`, and `card_V_eq_one` checked by `decide` over all 512 masks).
2. `decide` checks that the 192 masks are distinct (`ns_nodup`), that consecutive masks differ in
   one bit (`ns_chain`), and that no two masks two or more places apart do (`ns_far`).
3. `exists_walk` turns the list into a walk, which is a path because its support has no
   duplicates. `snake_exists` shows that its subgraph is induced: adjacent vertices of the path
   are consecutive (`ns_adj_consecutive`), so the edge between them is an edge of the walk.
4. A path in `Q_9` has fewer than 512 vertices, so the set of snake lengths is bounded and
   `191 ≤ LongestSnakeInTheBox 9`.

## Repository map

- `Challenge.lean`: the definitions and both statements. This is the file to audit.
- `Solution.lean`: the same statements, proved.
- `Snake9/Defs.lean`: the definitions again, for the proof to import.
- `Snake9/Proof.lean`: the snake and the proof.
- `comparator.json`: the declarations that `lake comparator` checks against `Challenge.lean`.
- `formalization.yaml`: provenance, authorship, automation and review information.

## Build and check

```bash
lake exe cache get
lake build
scripts/verify-comparator.sh
```

## Provenance

The witness snake was found by Orland et al. and is taken from their published data. The Lean code
was produced by an AI agent (Claude Opus 5.5, in Claude Code) under the direction of the
maintainer. It has been checked by the Lean kernel and Comparator, not reviewed line by line by a
human. See `formalization.yaml`.

## Licence

Apache License 2.0 for the Lean code. See `LICENSE`. The vertex list is mathematical data from
the paper's repository, credited above.
