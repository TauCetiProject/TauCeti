/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

import Mathlib.Tactic.LinearCombination

/-!
# The strongly regular equation

A finite simple graph `G` with adjacency matrix `A` is strongly regular with parameters
`(n, k, ℓ, μ)` (Mathlib's `SimpleGraph.IsSRGWith`) exactly when it has `n` vertices and
`A² = (ℓ - μ) A + (k - μ) I + μ J`, where `J` is the all-ones matrix. Since the `(v, w)` entry of
`A²` counts the common neighbours of `v` and `w`, an identity `A² = a A + b I + c J` says that
every degree is `b + c`, that adjacent vertices have `a + c` common neighbours and that distinct
nonadjacent vertices have `c`. This file proves this dictionary, bounds on the parameters, and
what small values of `ℓ` and `μ` say about common neighbours.

Mathlib's `SimpleGraph.IsSRGWith` admits the complete graph (with every `μ`) and the edgeless
graph (with every `ℓ`). The matrix equation and its converse hold in these cases as well; the
parameter bounds specify separately when a nonadjacent pair, an edge, or just a vertex is needed.

## Main results

* `SimpleGraph.adjMatrix_sq_eq_iff`: `A² = a A + b I + c J` in terms of degrees and numbers of
  common neighbours.
* `SimpleGraph.isSRGWith_iff_adjMatrix_sq_eq`: over a ring of characteristic zero, `G` is
  strongly regular with parameters `(n, k, ℓ, μ)` exactly when it has `n` vertices and
  `A² = (ℓ - μ) A + (k - μ) I + μ J`.
* `SimpleGraph.exists_isSRGWith_iff_exists_adjMatrix_sq_eq`: `G` is strongly regular for some
  parameters exactly when `A²` is a linear combination of `A`, `I` and `J` over a ring of
  characteristic zero.
* `SimpleGraph.IsSRGWith.le_of_ne_top`, `SimpleGraph.IsSRGWith.lt_of_ne_bot`: `μ ≤ k` when `G` is
  not complete, and `ℓ < k` when `G` has an edge.
* `SimpleGraph.IsSRGWith.two_mul_sub_add_two_le_of_ne_top` and
  `SimpleGraph.IsSRGWith.two_mul_sub_le`: the complement’s adjacent parameter does not truncate
  when the graph is not complete, and the outer subtraction in its nonadjacent parameter
  `n - (2 * k - ℓ)` does not truncate when the graph has a vertex. The inner subtraction does
  not truncate exactly when `ℓ ≤ 2 * k`, which is guaranteed if the graph has an edge.
* `SimpleGraph.IsSRGWith.succ_le_card`: `k + 1 ≤ n` when the graph has a vertex.
* `SimpleGraph.IsSRGWith.eq_top_iff`, `SimpleGraph.IsSRGWith.eq_top_iff_eq_top`: a strongly
  regular graph with a vertex is complete exactly when `k + 1 = n`, so of two strongly regular
  graphs with the same parameters, one is complete exactly when the other is.
* `SimpleGraph.IsSRGWith.ne_bot`: a strongly regular graph with `0 < μ` that is not complete has
  an edge.
* `SimpleGraph.IsSRGWith.ne_bot_of_pos`: a strongly regular graph with a vertex and `0 < k` has
  an edge.
* `SimpleGraph.IsSRGWith.connected_iff`: a strongly regular graph that is not complete is
  connected exactly when `0 < μ`.
* `SimpleGraph.IsSRGWith.param_eq_cast`: the parameter relation `k (k - ℓ - 1) = (n - k - 1) μ`
  with subtraction in a commutative ring.
* `SimpleGraph.IsSRGWith.card_eq_sq_add_one`: a strongly regular graph with parameters
  `(n, k, 0, 1)` and at least one vertex has `n = k² + 1`.
* `SimpleGraph.IsSRGWith.cliqueFree_three`: a strongly regular graph with `ℓ = 0` has no
  triangle.
* `SimpleGraph.IsSRGWith.commonNeighbors_subsingleton`,
  `SimpleGraph.IsSRGWith.commonNeighbors_nonempty`: two distinct vertices have at most one common
  neighbour when `ℓ ≤ 1` and `μ ≤ 1`, and two distinct nonadjacent vertices have one when `0 < μ`.

The connectedness criterion is adapted from `IsSRGWith.connected_iff` in the file
`ASGT/StronglyRegularGraphsAndDesigns/Basic.lean` of the project lean-ASGT
(https://github.com/bjbraams/lean-ASGT).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 9.1.2 and Theorem 9.1.3 (i), pp. 117–118.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Additional
  result 3c, p. 20.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-! ### The square of the adjacency matrix -/

section Square

variable [DecidableEq V] {R : Type*}

/-- `A² = a A + b I + c J` holds exactly when every vertex has degree `b + c`, every two adjacent
vertices have `a + c` common neighbours and every two distinct nonadjacent vertices have `c`
common neighbours. -/
theorem adjMatrix_sq_eq_iff [Semiring R] {a b c : R} :
    G.adjMatrix R ^ 2 = a • G.adjMatrix R + b • (1 : Matrix V V R) +
        c • Matrix.of (fun _ _ ↦ (1 : R)) ↔
      (∀ v, (G.degree v : R) = b + c) ∧
        (∀ v w, G.Adj v w → (Fintype.card (G.commonNeighbors v w) : R) = a + c) ∧
          Pairwise fun v w ↦ ¬G.Adj v w → (Fintype.card (G.commonNeighbors v w) : R) = c := by
  have hdiag (v : V) : (G.adjMatrix R ^ 2) v v = G.degree v := by
    rw [sq, adjMatrix_mul_self_apply_self]
  rw [← Matrix.ext_iff]
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun v w hne hvw ↦ ?_⟩,
    fun ⟨hdeg, hadj, hnadj⟩ v w ↦ ?_⟩
  · simpa [hdiag] using h v v
  · simpa [adjMatrix_sq_apply, hvw, hvw.ne] using h v w
  · simpa [adjMatrix_sq_apply, hvw, hne] using h v w
  · obtain rfl | hne := eq_or_ne v w
    · simpa [hdiag] using hdeg v
    · by_cases hvw : G.Adj v w
      · simpa [adjMatrix_sq_apply, hvw, hne] using hadj v w hvw
      · simpa [adjMatrix_sq_apply, hvw, hne] using hnadj hne hvw

/-! ### The strongly regular equation -/

/-- **The strongly regular equation.** Over a ring of characteristic zero, `G` is strongly
regular with parameters `(n, k, ℓ, μ)` exactly when it has `n` vertices and
`A² = (ℓ - μ) A + (k - μ) I + μ J`. -/
theorem isSRGWith_iff_adjMatrix_sq_eq [Ring R] [CharZero R] :
    G.IsSRGWith n k ℓ μ ↔ Fintype.card V = n ∧
      G.adjMatrix R ^ 2 = ((ℓ : R) - μ) • G.adjMatrix R + ((k : R) - μ) • (1 : Matrix V V R) +
        (μ : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  simp only [adjMatrix_sq_eq_iff, sub_add_cancel, Nat.cast_inj]
  exact ⟨fun ⟨hn, hk, hℓ, hμ⟩ ↦ ⟨hn, hk, hℓ, hμ⟩, fun ⟨hn, hk, hℓ, hμ⟩ ↦ ⟨hn, hk, hℓ, hμ⟩⟩

/-- **The strongly regular equation with arbitrary coefficients.** Over a ring of characteristic
zero, `G` is strongly regular for some parameters exactly when `A²` is a linear combination of
`A`, the identity `I` and the all-ones matrix `J`. -/
theorem exists_isSRGWith_iff_exists_adjMatrix_sq_eq [Ring R] [CharZero R] :
    (∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ) ↔
      ∃ a b c : R, G.adjMatrix R ^ 2 =
        a • G.adjMatrix R + b • (1 : Matrix V V R) + c • Matrix.of (fun _ _ ↦ (1 : R)) := by
  refine ⟨fun ⟨k, ℓ, μ, h⟩ ↦ ⟨_, _, _, (isSRGWith_iff_adjMatrix_sq_eq.1 h).2⟩, ?_⟩
  rintro ⟨a, b, c, h⟩
  obtain ⟨hdeg, hadj, hnadj⟩ := adjMatrix_sq_eq_iff.1 h
  -- A natural-number count with a constant value in `R` on a set of pairs is constant.
  have key (P : V → V → Prop) (f : V → V → ℕ) (x : R) (hf : ∀ v w, P v w → (f v w : R) = x) :
      ∃ m : ℕ, ∀ v w, P v w → f v w = m := by
    by_cases hP : ∃ v w, P v w
    · obtain ⟨v₀, w₀, h₀⟩ := hP
      exact ⟨f v₀ w₀, fun v w hvw ↦ by exact_mod_cast (hf v w hvw).trans (hf v₀ w₀ h₀).symm⟩
    · exact ⟨0, fun v w hvw ↦ (hP ⟨v, w, hvw⟩).elim⟩
  obtain ⟨k, hk⟩ := key (fun v w ↦ v = w) (fun v _ ↦ G.degree v) (b + c) (by grind)
  obtain ⟨ℓ, hℓ⟩ := key G.Adj (fun v w ↦ Fintype.card (G.commonNeighbors v w)) (a + c) hadj
  obtain ⟨μ, hμ⟩ := key (fun v w ↦ v ≠ w ∧ ¬G.Adj v w)
    (fun v w ↦ Fintype.card (G.commonNeighbors v w)) c fun v w h ↦ hnadj h.1 h.2
  exact ⟨k, ℓ, μ, rfl, fun v ↦ hk v v rfl, hℓ, fun v w hne hvw ↦ hμ v w ⟨hne, hvw⟩⟩

end Square

/-! ### Parameter bounds -/

/-- In a strongly regular graph that is not complete, `μ ≤ k`: two distinct nonadjacent
vertices have their `μ` common neighbours among the `k` neighbours of one of them. -/
theorem IsSRGWith.le_of_ne_top (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤) : μ ≤ k := by
  obtain ⟨v, w, hne, hvw⟩ := ne_top_iff_exists_not_adj.1 htop
  rw [← h.of_not_adj hne hvw, ← h.regular v]
  exact G.card_commonNeighbors_le_degree_left v w

/-- In a strongly regular graph with an edge, `ℓ < k`: two adjacent vertices `v`, `w` have their
`ℓ` common neighbours among the neighbours of `v` other than `w`. -/
theorem IsSRGWith.lt_of_ne_bot (h : G.IsSRGWith n k ℓ μ) (hbot : G ≠ ⊥) : ℓ < k := by
  obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.1 hbot
  rw [← h.of_adj v w hvw, ← h.regular v]
  exact hvw.card_commonNeighbors_lt_degree

/-- If a strongly regular graph is not complete, then `2 * k - μ + 2 ≤ n`: a nonadjacent pair
and the union of their neighborhoods are disjoint. This ensures that the adjacent common-neighbor
parameter in `SimpleGraph.IsSRGWith.compl` does not truncate. -/
theorem IsSRGWith.two_mul_sub_add_two_le_of_ne_top (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤) :
    2 * k - μ + 2 ≤ n := by
  classical
  obtain ⟨a, b, hab, hnab⟩ := ne_top_iff_exists_not_adj.1 htop
  have ha : a ∉ G.neighborFinset a ∪ G.neighborFinset b := by
    simp [hnab, adj_comm]
  have hb : b ∉ insert a (G.neighborFinset a ∪ G.neighborFinset b) := by
    simp [hab.symm, hnab]
  have hcard := Finset.card_lt_univ_of_notMem hb
  rw [Finset.card_insert_of_notMem ha, h.card_neighborFinset_union_of_not_adj hab hnab,
    h.card] at hcard
  omega

/-- In a strongly regular graph with a vertex, `2 * k - ℓ ≤ n`, so the outer subtraction in
`n - (2 * k - ℓ)`, the nonadjacent common-neighbor parameter in `SimpleGraph.IsSRGWith.compl`,
does not truncate. The inner subtraction does not truncate exactly when `ℓ ≤ 2 * k`, which
follows from `SimpleGraph.IsSRGWith.lt_of_ne_bot` if the graph has an edge. -/
theorem IsSRGWith.two_mul_sub_le (h : G.IsSRGWith n k ℓ μ) (v : V) : 2 * k - ℓ ≤ n := by
  classical
  by_cases hbot : G = ⊥
  · subst G
    have hk : k = 0 := by
      rw [← h.regular v, degree_eq_zero]
      exact IsIsolated.bot
    simp only [hk, Nat.mul_zero, Nat.zero_sub, Nat.zero_le]
  · obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1 hbot
    rw [← h.card_neighborFinset_union_of_adj hab, ← h.card]
    exact Finset.card_le_univ _

/-- A strongly regular graph with `0 < μ` that is not complete has an edge. -/
theorem IsSRGWith.ne_bot (h : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (htop : G ≠ ⊤) : G ≠ ⊥ := by
  obtain ⟨v, w, hne, hvw⟩ := ne_top_iff_exists_not_adj.1 htop
  obtain ⟨⟨u, hu⟩⟩ : Nonempty (G.commonNeighbors v w) := by
    rw [← Fintype.card_pos_iff, h.of_not_adj hne hvw]
    exact hμ
  exact ne_bot_iff_exists_adj.2 ⟨v, u, ((G.mem_commonNeighbors).1 hu).1⟩

/-- A strongly regular graph with a vertex and `0 < k` has an edge. -/
theorem IsSRGWith.ne_bot_of_pos (h : G.IsSRGWith n k ℓ μ) (v : V) (hk : 0 < k) : G ≠ ⊥ := by
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).1 (h.regular v ▸ hk)
  exact ne_bot_iff_exists_adj.2 ⟨v, w, hvw⟩

/-- A strongly regular graph with a vertex has at least `k + 1` vertices. -/
theorem IsSRGWith.succ_le_card (h : G.IsSRGWith n k ℓ μ) (v : V) : k + 1 ≤ n := by
  rw [← h.card, ← h.regular v]
  exact G.degree_lt_card_verts v

/-- A strongly regular graph is complete exactly when its degree is one less than its number of
vertices, or it has no vertex. -/
theorem IsSRGWith.eq_top_iff (h : G.IsSRGWith n k ℓ μ) : G = ⊤ ↔ (0 < n → k + 1 = n) := by
  rw [eq_top_iff_forall_isUniversal]
  refine ⟨fun hG hn ↦ ?_, fun hk v ↦ ?_⟩
  · obtain ⟨v⟩ := Fintype.card_pos_iff.1 (h.card ▸ hn)
    have hv := (G.degree_eq_card_sub_one v).2 (hG v)
    rw [h.regular, h.card] at hv
    omega
  · rw [← degree_eq_card_sub_one, h.regular, h.card]
    have := hk (h.card ▸ Fintype.card_pos_iff.2 ⟨v⟩)
    omega

/-- Of two strongly regular graphs with the same parameters, one is complete exactly when the other
is. -/
theorem IsSRGWith.eq_top_iff_eq_top {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hG : G.IsSRGWith n k ℓ μ) (hH : H.IsSRGWith n k ℓ μ) :
    G = ⊤ ↔ H = ⊤ :=
  hG.eq_top_iff.trans hH.eq_top_iff.symm

/-- **The parameter relation in a commutative ring.** For a strongly regular graph with at least
one vertex, `k (k - ℓ - 1) = (n - k - 1) μ` with subtraction in any commutative ring, in
particular in `ℤ` and `ℝ`. Mathlib's `SimpleGraph.IsSRGWith.param_eq` is the same relation with
truncated subtraction in `ℕ`. -/
theorem IsSRGWith.param_eq_cast {R : Type*} [CommRing R] (h : G.IsSRGWith n k ℓ μ)
    (hn : 0 < n) : (k : R) * ((k : R) - ℓ - 1) = ((n : R) - k - 1) * μ := by
  obtain ⟨v⟩ : Nonempty V := by rw [← Fintype.card_pos_iff, h.card]; exact hn
  have hkn : k + 1 ≤ n := h.succ_le_card v
  have hR : ((n : R) - k - 1) * μ = (((n - k - 1) * μ : ℕ) : R) := by
    push_cast [Nat.sub_sub, Nat.cast_sub hkn]
    ring
  have hL : (k : R) * ((k : R) - ℓ - 1) = ((k * (k - ℓ - 1) : ℕ) : R) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hℓk : ℓ + 1 ≤ k := h.lt_of_ne_bot (h.ne_bot_of_pos v hk)
    push_cast [Nat.sub_sub, Nat.cast_sub hℓk]
    ring
  rw [hL, hR, h.param_eq G hn]

/-- A strongly regular graph with parameters `(n, k, 0, 1)` and at least one vertex has
`n = k² + 1` vertices: the parameter relation reads `k (k - 1) = n - k - 1`. -/
theorem IsSRGWith.card_eq_sq_add_one (h : G.IsSRGWith n k 0 1) (hn : 0 < n) :
    n = k ^ 2 + 1 := by
  have hparam := h.param_eq_cast (R := ℤ) hn
  push_cast at hparam
  exact_mod_cast (by linear_combination -hparam : (n : ℤ) = k ^ 2 + 1)

/-- **Connectedness of a strongly regular graph.** A strongly regular graph that is not complete
is connected exactly when `0 < μ`, that is, when two distinct nonadjacent vertices always have a
common neighbour. -/
theorem IsSRGWith.connected_iff (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤) :
    G.Connected ↔ 0 < μ := by
  obtain ⟨v, w, hne, hvw⟩ := ne_top_iff_exists_not_adj.1 htop
  have hcn {a b : V} (hab : a ≠ b) (hna : ¬G.Adj a b) :
      0 < μ ↔ Nonempty (G.commonNeighbors a b) := by
    rw [← h.of_not_adj hab hna, Fintype.card_pos_iff]
  refine ⟨fun hc ↦ ?_, fun hμ ↦ ?_⟩
  · by_contra hμ
    have key {a b : V} (p : G.Walk a b) : a = b ∨ G.Adj a b := by
      induction p with
      | nil => exact .inl rfl
      | @cons a u b hau _ ih =>
        rcases ih with rfl | hub
        · exact .inr hau
        by_contra! hab
        exact hμ ((hcn hab.1 hab.2).2 ⟨⟨u, hau, hub.symm⟩⟩)
    exact hvw ((key (hc v w).some).resolve_left hne)
  · have : Nontrivial V := ⟨v, w, hne⟩
    exact connected_iff_ediam_ne_top.2 (by simp [h.ediam_eq_two htop hμ.ne'])

/-! ### Common neighbours -/

/-- A strongly regular graph with `ℓ = 0` has no triangle. -/
theorem IsSRGWith.cliqueFree_three (h : G.IsSRGWith n k 0 μ) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
  have hcard := h.of_adj a b hab
  rw [Fintype.card_eq_zero_iff] at hcard
  exact hcard.false ⟨c, G.mem_commonNeighbors.2 ⟨hac, hbc⟩⟩

/-- In a strongly regular graph with `ℓ ≤ 1` and `μ ≤ 1`, two distinct vertices have at most one
common neighbour. -/
theorem IsSRGWith.commonNeighbors_subsingleton (h : G.IsSRGWith n k ℓ μ) (hℓ : ℓ ≤ 1)
    (hμ : μ ≤ 1) {v w : V} (hvw : v ≠ w) : (G.commonNeighbors v w).Subsingleton := by
  have hle : Fintype.card (G.commonNeighbors v w) ≤ 1 := by
    by_cases hadj : G.Adj v w
    · rwa [h.of_adj v w hadj]
    · rwa [h.of_not_adj hvw hadj]
  exact (Set.subsingleton_coe _).1 (Fintype.card_le_one_iff_subsingleton.1 hle)

/-- In a strongly regular graph with `0 < μ`, two distinct nonadjacent vertices have a common
neighbour. -/
theorem IsSRGWith.commonNeighbors_nonempty (h : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) {v w : V}
    (hvw : v ≠ w) (hadj : ¬G.Adj v w) : (G.commonNeighbors v w).Nonempty := by
  rw [← Set.nonempty_coe_sort, ← Fintype.card_pos_iff, h.of_not_adj hvw hadj]
  exact hμ

end SimpleGraph
