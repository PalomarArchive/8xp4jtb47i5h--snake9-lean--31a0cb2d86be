module

public import Mathlib

@[expose] public section

/-!
# Snake-in-the-box in dimension 9

The definitions below, and the theorem `snake_dim_nine_lower_bound`, are copied verbatim from the
Formal Conjectures repository, `FormalConjectures/Wikipedia/SnakeInTheBox.lean` at commit
`2c24ebe7eb2a79b47f9ffcab618cd611c2bc1ea6` (Copyright The Formal Conjectures Authors, Apache
License 2.0). The theorem `snake_dim_nine_ge_191` is stated here, with the same definitions, for
the record length 191 found by Orland et al. (arXiv:2607.15270, 2026).
-/

universe u

namespace SnakeInBox

open SimpleGraph symmDiff

/--
A graph on the power set of `Fin n`, where two sets are adjacent if they differ by a single element.
-/
def Hypercube (n : ℕ) : SimpleGraph (Finset (Fin n)) := fromRel fun a b => (a ∆ b).card = 1

/--
A subgraph `G'` is a 'snake' of length `k` in graph `G` if it is an induced path of length `k`.
-/
def IsSnakeInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u v : V, ∃ (P : G.Walk u v), P.IsPath ∧ G' = P.toSubgraph ∧ P.length = k

/--
The length of the longest induced path (or 'snake') in a graph `G`.
-/
noncomputable def LongestSnakeInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsSnakeInGraphOfLength G S k}

/--
The length of the longest snake for the `Hypercube n` graph.
-/
noncomputable def LongestSnakeInTheBox (n : ℕ) : ℕ := LongestSnakeInGraph <| Hypercube n

/--
The best length found so far for dimension nine is 190.
-/
theorem snake_dim_nine_lower_bound : 190 ≤ LongestSnakeInTheBox 9 := by
  sorry

/--
The 9-dimensional hypercube contains a snake (an induced path) of length 191. This is the record
of Orland, Fagan, Tarquini, Passaro, Manko, Heyes, Gruen, Butbaia, Tan and Gukov
(arXiv:2607.15270, 2026), which improved Wynn's record of 190 from 2012.
-/
theorem snake_dim_nine_ge_191 : 191 ≤ LongestSnakeInTheBox 9 := by
  sorry

end SnakeInBox
