module

public import Snake9.Defs

@[expose] public section

/-!
# A snake of length 191 in the 9-dimensional hypercube

The vertex `k < 512` of the hypercube stands for the set of positions of the 1-bits of `k`, so
two vertices are adjacent exactly when their bitmasks differ in one bit. The snake is the record
snake of Orland et al. (arXiv:2607.15270, 2026), taken from the first row of `record_snakes.csv`
in https://github.com/Math-AI-Caltech/Snake-in-the-Box. Its 192 vertices are checked by
`decide`: they are distinct, consecutive ones differ in one bit, and no other two differ in one
bit.
-/

open SimpleGraph Finset symmDiff

namespace Snake9Proof

open SnakeInBox

/-- The vertex of the hypercube given by a bitmask. -/
def V (k : ℕ) : Finset (Fin 9) := univ.filter fun i => k.testBit i

/-- The bitmasks with exactly one bit among the low nine. -/
def isPow2 (x : ℕ) : Bool :=
  x == 1 || x == 2 || x == 4 || x == 8 || x == 16 || x == 32 || x == 64 || x == 128 || x == 256

theorem mem_V (k : ℕ) (i : Fin 9) : i ∈ V k ↔ k.testBit i = true := by simp [V]

theorem V_symmDiff (a b : ℕ) : V a ∆ V b = V (a ^^^ b) := by
  ext i
  rw [Finset.mem_symmDiff, mem_V, mem_V, mem_V, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem card_V_eq_one : ∀ x : Fin 512, (V x).card = 1 ↔ isPow2 x = true := by
  decide +kernel

theorem V_inj {a b : ℕ} (ha : a < 512) (hb : b < 512) (h : V a = V b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 9
  · have := mem_V a ⟨i, hi⟩
    rw [h, mem_V] at this
    exact Bool.eq_iff_iff.2 this.symm
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem adj_iff {a b : ℕ} (ha : a < 512) (hb : b < 512) :
    (Hypercube 9).Adj (V a) (V b) ↔ isPow2 (a ^^^ b) = true := by
  have hx : a ^^^ b < 512 := Nat.xor_lt_two_pow (n := 9) ha hb
  have hc := card_V_eq_one ⟨a ^^^ b, hx⟩
  simp only at hc
  rw [Hypercube, fromRel_adj, symmDiff_comm (V b), V_symmDiff, or_self, hc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun e => ?_, h⟩
    rw [V_inj ha hb e, Nat.xor_self] at h
    exact absurd h (by decide)

/-! ## The snake -/

/-- The 192 vertices of the snake, as bitmasks. -/
def ns : List ℕ := [
  0, 1, 17, 19, 18, 26, 30, 28, 29, 13, 15, 7, 6, 70, 78, 76, 72, 200, 192, 193, 209, 211, 210,
  214, 222, 220, 221, 205, 207, 199, 455, 471, 469, 468, 452, 460, 462, 458, 474, 475, 473, 457,
  393, 397, 413, 412, 414, 406, 402, 400, 144, 152, 153, 155, 159, 151, 149, 133, 132, 140, 142,
  138, 130, 131, 387, 259, 258, 266, 270, 268, 260, 276, 277, 279, 287, 283, 281, 280, 344, 348,
  350, 342, 338, 339, 337, 321, 325, 333, 335, 331, 75, 91, 95, 87, 85, 84, 80, 112, 114, 118,
  126, 124, 125, 109, 105, 361, 377, 379, 378, 362, 366, 364, 356, 372, 373, 375, 359, 295, 303,
  301, 317, 316, 318, 310, 306, 307, 305, 289, 288, 296, 424, 168, 160, 161, 177, 179, 178, 186,
  190, 188, 189, 173, 175, 167, 166, 422, 420, 436, 437, 439, 447, 443, 427, 491, 495, 493, 485,
  481, 497, 499, 498, 502, 510, 508, 504, 248, 249, 251, 255, 247, 245, 244, 228, 236, 238, 234,
  226, 227, 99, 35, 34, 42, 46, 44, 36, 37, 53, 55, 63, 59, 57, 56]

theorem ns_length : ns.length = 192 := by decide +kernel

theorem ns_lt : ∀ x ∈ ns, x < 512 := by decide +kernel

theorem ns_nodup : ns.Nodup := by decide +kernel

/-- Consecutive bitmasks differ in exactly one bit. -/
def chainOK : List ℕ → Bool
  | a :: b :: rest => isPow2 (a ^^^ b) && chainOK (b :: rest)
  | _ => true

/-- No bitmask differs in exactly one bit from a bitmask two or more places later. -/
def farOK : List ℕ → Bool
  | [] => true
  | x :: rest => (rest.drop 1).all (fun z => !isPow2 (x ^^^ z)) && farOK rest

theorem ns_chain : chainOK ns = true := by decide +kernel

theorem ns_far : farOK ns = true := by decide +kernel

theorem far_spec : ∀ (l : List ℕ), farOK l = true → ∀ (i j : ℕ) (hi : i < l.length)
    (hj : j < l.length), i + 1 < j → isPow2 (l[i] ^^^ l[j]) = false
  | [], _, i, j, hi, _, _ => absurd hi (by simp)
  | x :: rest, h, i, j, hi, hj, hij => by
      simp only [farOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true] at h
      cases i with
      | zero =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
        have hmem : rest[j' + 1]'(by simp at hj; omega) ∈ rest.drop 1 := by
          rw [List.mem_iff_getElem]
          exact ⟨j', by simp at hj ⊢; omega, by simp⟩
        simpa using h.1 _ hmem
      | succ i' =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simpa using far_spec rest h.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)

/-- Bitmasks in the snake that differ in one bit are consecutive. -/
theorem ns_adj_consecutive (i j : ℕ) (hi : i < ns.length) (hj : j < ns.length)
    (h : isPow2 (ns[i] ^^^ ns[j]) = true) : i + 1 = j ∨ j + 1 = i := by
  by_contra hc
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := far_spec ns ns_far i j hi hj (by omega)
    rw [this] at h; exact absurd h (by decide)
  · rw [Nat.xor_self] at h; exact absurd h (by decide)
  · have := far_spec ns ns_far j i hj hi (by omega)
    rw [Nat.xor_comm, this] at h; exact absurd h (by decide)

/-- A list of bitmasks below 512 whose consecutive entries differ in one bit is the support of a
walk in the hypercube. -/
theorem exists_walk : ∀ (l : List ℕ) (a : ℕ), (∀ x ∈ a :: l, x < 512) → chainOK (a :: l) = true →
    ∃ b, ∃ P : (Hypercube 9).Walk (V a) b, P.support = (a :: l).map V
  | [], a, _, _ => ⟨V a, Walk.nil, rfl⟩
  | b :: rest, a, hlt, hc => by
      simp only [chainOK, Bool.and_eq_true] at hc
      have hadj : (Hypercube 9).Adj (V a) (V b) :=
        (adj_iff (hlt a (by simp)) (hlt b (by simp))).2 hc.1
      obtain ⟨c, P, hP⟩ := exists_walk rest b (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hc.2
      exact ⟨c, Walk.cons hadj P, by simp [hP]⟩

theorem snake_exists : ∃ S : (Hypercube 9).Subgraph, IsSnakeInGraphOfLength (Hypercube 9) S 191 := by
  obtain ⟨a, rest, hns⟩ : ∃ a rest, ns = a :: rest := ⟨_, _, rfl⟩
  obtain ⟨b, P, hP⟩ := exists_walk rest a (hns ▸ ns_lt) (hns ▸ ns_chain)
  rw [← hns] at hP
  have hlen : P.length = 191 := by
    have := P.length_support
    rw [hP, List.length_map, ns_length] at this
    omega
  have hnodup : P.support.Nodup := by
    rw [hP]
    exact ns_nodup.map_on fun x hx y hy e => V_inj (ns_lt x hx) (ns_lt y hy) e
  have hget : ∀ i (hi : i ≤ P.length), P.getVert i = V (ns[i]'(by rw [ns_length]; omega)) := by
    intro i hi
    rw [Walk.getVert_eq_support_getElem P hi]
    simp [hP]
  refine ⟨P.toSubgraph, ?_, V a, b, P, Walk.IsPath.mk' hnodup, rfl, hlen⟩
  intro v hv w hw hadj
  rw [Walk.mem_verts_toSubgraph, hP, List.mem_map] at hv hw
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, rfl⟩ := hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  have hxy := (adj_iff (ns_lt _ (List.getElem_mem hi)) (ns_lt _ (List.getElem_mem hj))).1 hadj
  rcases ns_adj_consecutive i j hi hj hxy with rfl | rfl
  · have := P.toSubgraph_adj_getVert (i := i) (by rw [hlen]; rw [ns_length] at hj; omega)
    rwa [hget i (by rw [hlen]; rw [ns_length] at hj; omega),
      hget (i + 1) (by rw [hlen]; rw [ns_length] at hj; omega)] at this
  · have := P.toSubgraph_adj_getVert (i := j) (by rw [hlen]; rw [ns_length] at hi; omega)
    rw [hget j (by rw [hlen]; rw [ns_length] at hi; omega),
      hget (j + 1) (by rw [hlen]; rw [ns_length] at hi; omega)] at this
    exact this.symm

theorem bddAbove_snakes :
    BddAbove {k | ∃ S : (Hypercube 9).Subgraph, IsSnakeInGraphOfLength (Hypercube 9) S k} := by
  refine ⟨Fintype.card (Finset (Fin 9)), ?_⟩
  rintro k ⟨S, -, u, v, P, hP, -, rfl⟩
  exact hP.length_lt.le

theorem snake_dim_nine_ge_191 : 191 ≤ LongestSnakeInTheBox 9 :=
  le_csSup bddAbove_snakes snake_exists

theorem snake_dim_nine_lower_bound : 190 ≤ LongestSnakeInTheBox 9 :=
  le_trans (by norm_num) snake_dim_nine_ge_191

end Snake9Proof
