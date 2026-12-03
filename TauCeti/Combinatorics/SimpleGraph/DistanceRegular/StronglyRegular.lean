/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Basic

/-!
# Strongly regular graphs are the distance-regular graphs of diameter two

A finite graph is distance-regular of diameter `2` exactly when it is connected, not complete and
strongly regular. A connected strongly regular graph `(n, k, ℓ, μ)` that is not complete then has
intersection array `{b_0, b_1; c_1, c_2} = {k, k - ℓ - 1; 1, μ}`.

## Main results

* `SimpleGraph.isDistanceRegular_iff_card_adj_dist_eq`: a graph is distance-regular exactly when
  it is connected and, for every `j`, the number of neighbours of `y` at distance `j` from `x`
  depends only on the distance from `x` to `y`.
* `SimpleGraph.IsSRGWith.diam_eq_two`: a connected strongly regular graph that is not complete has
  diameter `2`.
* `SimpleGraph.IsSRGWith.isDistanceRegular`: a connected strongly regular graph is
  distance-regular (of diameter at most `1` when it is complete).
* `SimpleGraph.isDistanceRegular_and_diam_eq_two_iff`: the distance-regular graphs of diameter
  `2` are the connected strongly regular graphs that are not complete.
* `SimpleGraph.IsSRGWith.intersectionArray`: such a graph has `b_0 = k`, `b_1 = k - ℓ - 1`,
  `c_1 = 1` and `c_2 = μ`.

The proofs are adapted from the file
`ASGT/AssociationSchemesAndDistanceRegularGraphs/DistanceRegular.lean` of the project lean-ASGT
(https://github.com/bjbraams/lean-ASGT).

## References

* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, §1.2, p. 18.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A graph is distance-regular exactly when it is connected and, for every `j`, the number of
neighbours of `y` at distance `j` from `x` depends only on the distance from `x` to `y`. -/
theorem isDistanceRegular_iff_card_adj_dist_eq :
    G.IsDistanceRegular ↔ G.Connected ∧ ∀ x y x' y' : V, G.dist x y = G.dist x' y' → ∀ j,
      #{z | G.Adj y z ∧ G.dist x z = j} = #{z | G.Adj y' z ∧ G.dist x' z = j} := by
  refine ⟨fun hG ↦ ⟨hG.connected, fun x y x' y' h j ↦ ?_⟩, fun ⟨hc, hG⟩ ↦ ?_⟩
  · rw [hG.card_adj_dist_eq_intersectionCount, hG.card_adj_dist_eq_intersectionCount, h]
  refine (isDistanceRegular_def G).2 ⟨hc, fun x y x' y' h ↦
    ⟨?_, by simpa only [h] using hG x y x' y' h (G.dist x y + 1)⟩⟩
  rw [card_adj_dist_add_one_eq_card_sub_one (hc x y),
    card_adj_dist_add_one_eq_card_sub_one (hc x' y')]
  simpa only [h] using hG x y x' y' h (G.dist x y - 1)

namespace IsSRGWith

variable {n k ℓ μ : ℕ}

/-- A connected strongly regular graph that is not complete has diameter `2`. -/
theorem diam_eq_two (h : G.IsSRGWith n k ℓ μ) (hc : G.Connected) (htop : G ≠ ⊤) :
    G.diam = 2 := by
  obtain ⟨x, y, hxy, -⟩ := ne_top_iff_exists_not_adj.1 htop
  have : Nontrivial V := ⟨x, y, hxy⟩
  rw [diam, h.ediam_eq_two htop ((h.connected_iff htop).1 hc).ne']
  rfl

/-- A connected strongly regular graph is distance-regular. A complete graph is included: it is
distance-regular of diameter at most `1`. -/
theorem isDistanceRegular (h : G.IsSRGWith n k ℓ μ) (hc : G.Connected) :
    G.IsDistanceRegular := by
  have : Nonempty V := hc.nonempty
  have hle (x y : V) : G.dist x y ≤ 2 := by
    obtain rfl | htop := eq_or_ne G ⊤
    · obtain rfl | hxy := eq_or_ne x y
      · simp
      · rw [dist_eq_one_iff_adj.2 ((top_adj x y).2 hxy)]
        omega
    exact h.diam_eq_two hc htop ▸ dist_le_diam (connected_iff_ediam_ne_top.1 hc)
  refine isDistanceRegular_iff_card_adj_dist_eq.2 ⟨hc, fun x y u v hdist j ↦ ?_⟩
  have hadj : G.Adj x y ↔ G.Adj u v := by simp only [← dist_eq_one_iff_adj, hdist]
  have hdiag : x = y ↔ u = v := by simp only [← hc.dist_eq_zero_iff, hdist]
  have h0 : #{z | G.Adj y z ∧ G.dist x z = 0} = #{z | G.Adj v z ∧ G.dist u z = 0} := by
    simp only [hc.preconnected.card_adj_dist_eq_zero, hadj]
  have h1 : #{z | G.Adj y z ∧ G.dist x z = 1} = #{z | G.Adj v z ∧ G.dist u z = 1} := by
    by_cases hxy : x = y
    · obtain rfl := hxy
      obtain rfl := hdiag.1 rfl
      rw [card_adj_dist_eq_one_eq_degree, card_adj_dist_eq_one_eq_degree, h.regular.degree_eq,
        h.regular.degree_eq]
    rw [card_adj_dist_eq_one_eq_card_commonNeighbors, card_adj_dist_eq_one_eq_card_commonNeighbors]
    by_cases hae : G.Adj x y
    · rw [h.of_adj _ _ hae, h.of_adj _ _ (hadj.1 hae)]
    · rw [h.of_not_adj hxy hae, h.of_not_adj (mt hdiag.2 hxy) (mt hadj.2 hae)]
  have hsum (a b : V) : #{z | G.Adj b z ∧ G.dist a z = 0} + #{z | G.Adj b z ∧ G.dist a z = 1} +
      #{z | G.Adj b z ∧ G.dist a z = 2} = k := by
    rw [← h.regular b, ← card_neighborFinset_eq_degree,
      card_eq_sum_card_fiberwise (s := G.neighborFinset b) (f := G.dist a) (t := {0, 1, 2})
        fun z _ ↦ by
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
          have := hle a z
          omega,
      neighborFinset_eq_filter]
    simp [filter_filter, add_assoc]
  obtain rfl | rfl | rfl | hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ 2 < j := by omega
  · exact h0
  · exact h1
  · have := hsum x y
    have := hsum u v
    omega
  · have hout (a b : V) : #{z | G.Adj b z ∧ G.dist a z = j} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ hz ↦ by have := hle a z; omega)
    rw [hout, hout]

end IsSRGWith

/-- **Strongly regular graphs are the distance-regular graphs of diameter two.** A finite graph is
distance-regular of diameter `2` exactly when it is connected, not complete and strongly regular.
-/
theorem isDistanceRegular_and_diam_eq_two_iff :
    G.IsDistanceRegular ∧ G.diam = 2 ↔
      G.Connected ∧ G ≠ ⊤ ∧ ∃ n k ℓ μ, G.IsSRGWith n k ℓ μ := by
  refine ⟨fun ⟨hr, hd⟩ ↦ ?_, fun ⟨hc, htop, n, k, ℓ, μ, h⟩ ↦
    ⟨h.isDistanceRegular hc, h.diam_eq_two hc htop⟩⟩
  have : Nonempty V := hr.connected.nonempty
  have hle (x y : V) : G.dist x y ≤ 2 :=
    hd ▸ dist_le_diam (connected_iff_ediam_ne_top.1 hr.connected)
  have htop : G ≠ ⊤ := by
    rintro rfl
    obtain ⟨x, y, hxy⟩ := (⊤ : SimpleGraph V).exists_dist_eq_diam
    obtain rfl | hne := eq_or_ne x y
    · simp [hd] at hxy
    · rw [dist_eq_one_iff_adj.2 ((top_adj x y).2 hne), hd] at hxy
      omega
  refine ⟨hr.connected, htop, Fintype.card V, G.intersectionB 0, G.intersectionCount 1 1,
    G.intersectionCount 2 1, rfl, hr.isRegularOfDegree, fun x y hxy ↦ ?_, fun x y hxy hna ↦ ?_⟩
  · rw [← card_adj_dist_eq_one_eq_card_commonNeighbors, ← dist_eq_one_iff_adj.2 hxy,
      hr.card_adj_dist_eq_intersectionCount]
  · have hne0 := mt hr.connected.dist_eq_zero_iff.1 hxy
    have hne1 := mt dist_eq_one_iff_adj.1 hna
    have h2 : G.dist x y = 2 := by have := hle x y; omega
    rw [← card_adj_dist_eq_one_eq_card_commonNeighbors, ← h2, hr.card_adj_dist_eq_intersectionCount]

/-- **The intersection array of a strongly regular graph.** A connected strongly regular graph
`(n, k, ℓ, μ)` that is not complete has intersection array `{k, k - ℓ - 1; 1, μ}`: `b_0 = k`,
`b_1 = k - ℓ - 1`, `c_1 = 1` and `c_2 = μ`. -/
theorem IsSRGWith.intersectionArray {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) (hc : G.Connected)
    (htop : G ≠ ⊤) :
    G.intersectionB 0 = k ∧ G.intersectionB 1 = k - ℓ - 1 ∧ G.intersectionC 1 = 1 ∧
      G.intersectionC 2 = μ := by
  have hr := h.isDistanceRegular hc
  have hd := h.diam_eq_two hc htop
  have : Nonempty V := hc.nonempty
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam (G := G) (i := 1) (by omega)
  have hA : G.intersectionA 1 = ℓ := by
    rw [intersectionA_def, ← hxy, ← hr.card_adj_dist_eq_intersectionCount, hxy,
      card_adj_dist_eq_one_eq_card_commonNeighbors]
    exact h.of_adj x y (dist_eq_one_iff_adj.1 hxy)
  have hB0 : G.intersectionB 0 = k := (hr.isRegularOfDegree x).symm.trans (h.regular x)
  have hC1 := intersectionC_one (G := G) (by omega)
  have hs := hr.intersectionA_add_intersectionB_add_intersectionC (i := 1) (by omega)
  obtain ⟨u, v, huv, hna⟩ := ne_top_iff_exists_not_adj.1 htop
  have h2 : G.dist u v = 2 := by
    have := hd ▸ dist_le_diam (connected_iff_ediam_ne_top.1 hc) (u := u) (v := v)
    have := mt hc.dist_eq_zero_iff.1 huv
    have := mt dist_eq_one_iff_adj.1 hna
    omega
  refine ⟨hB0, by omega, hC1, ?_⟩
  rw [intersectionC_def, ← h2, ← hr.card_adj_dist_eq_intersectionCount, h2,
    card_adj_dist_eq_one_eq_card_commonNeighbors]
  exact h.of_not_adj huv hna

end SimpleGraph
