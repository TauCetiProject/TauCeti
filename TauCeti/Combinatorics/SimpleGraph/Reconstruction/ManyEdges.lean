/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Reconstruction.NashWilliams
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Lovász's and Müller's edge reconstruction theorems

A graph `G` on a finite vertex type `V` with `n` vertices and `m = e(G)` edges is
edge-reconstructible if it has many edges. Both criteria of Nash-Williams apply with `F = ⊥`, the
edgeless graph on `V`.

*Lovász.* If `n * (n - 1) < 4 * m`, then for every graph `H` with `m` edges and every permutation
`σ` of `V`, the sum of the edge counts of `G` and `H.comap σ`, with shared edges counted twice,
exceeds `n.choose 2`, so they share an edge. Hence `arrowCount G H ⊥ = 0` for every graph `H`
edge-hypomorphic to `G` (`SimpleGraph.arrowCount_eq_zero_of_lt`), and the first criterion applies.

*Müller.* Every permutation of `V` is a labelled copy of `⊥` in `G`, so
`G.labelledCopyCount ⊥ = n !` (`SimpleGraph.labelledCopyCount_bot`). If `2 * n ! < 2 ^ m`, then
the second criterion applies, since `G` has at least one automorphism.

*Logarithmic form.* Müller's bound: if `n * logb 2 n < m` and `n ≥ 2`, then `n ^ n < 2 ^ m`, and
`2 * n ! ≤ n * n ^ (n - 1) = n ^ n` (`Nat.factorial_le_pow_sub_one`), so Müller's condition
holds. If `n ≤ 1`, then `G` has no edge.

*Example.* The cycle `C₄` has four vertices and four edges, and `4 * 3 < 4 * 4`, so Lovász's
theorem applies to it. For the cycles `C_n` with `n ≥ 5` Lovász's condition fails.

## Main statements

* `SimpleGraph.isEdgeReconstructible_of_card_mul_sub_one_lt`: **Lovász's theorem**, a graph with
  `n * (n - 1) < 4 * e(G)` is edge-reconstructible.
* `SimpleGraph.isEdgeReconstructible_of_two_mul_factorial_lt`: **Müller's theorem**, a graph with
  `2 * n ! < 2 ^ e(G)` is edge-reconstructible.
* `SimpleGraph.isEdgeReconstructible_of_card_mul_logb_lt`: **Müller's bound**, a graph with
  `n * logb 2 n < e(G)` is edge-reconstructible.
* `SimpleGraph.isEdgeReconstructible_cycleGraph_four`: the cycle `C₄` is edge-reconstructible, by
  Lovász's theorem.

## References

* J. A. Bondy, U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer, 2008,
  §2.7, Corollary 2.28.
* V. Müller, *The edge reconstruction hypothesis is true for graphs with more than n·log₂n edges*,
  J. Combin. Theory Ser. B 22 (1977) 281-283.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Finite V]

/-- **Lovász's theorem.** A graph `G` with `n` vertices and `e(G)` edges is edge-reconstructible if
`n * (n - 1) < 4 * e(G)`, that is, if `G` has more than half of the `n.choose 2` possible edges. -/
theorem isEdgeReconstructible_of_card_mul_sub_one_lt {G : SimpleGraph V}
    (h : Nat.card V * (Nat.card V - 1) < 4 * G.edgeSet.ncard) :
    G.IsEdgeReconstructible := by
  refine isEdgeReconstructible_of_forall_arrowCount_eq bot_le fun H hH => ?_
  have hm := hH.ncard_edgeSet_eq
  have hlt : (Nat.card V).choose 2 + (⊥ : SimpleGraph V).edgeSet.ncard <
      G.edgeSet.ncard + H.edgeSet.ncard := by
    rw [edgeSet_bot, Set.ncard_empty, Nat.choose_two_right]
    generalize Nat.card V * (Nat.card V - 1) = k at h ⊢
    omega
  rw [arrowCount_eq_zero_of_lt hlt, arrowCount_eq_zero_of_lt (by omega)]

/-- **Müller's theorem.** A graph `G` with `n` vertices and `e(G)` edges is edge-reconstructible if
`2 * n ! < 2 ^ e(G)`. -/
theorem isEdgeReconstructible_of_two_mul_factorial_lt {G : SimpleGraph V}
    (h : 2 * (Nat.card V).factorial < 2 ^ G.edgeSet.ncard) :
    G.IsEdgeReconstructible := by
  have := Fintype.ofFinite V
  refine isEdgeReconstructible_of_two_mul_labelledCopyCount_lt bot_le ?_
  simpa [Nat.descFactorial_self, Nat.card_eq_fintype_card] using
    h.trans_le (Nat.le_mul_of_pos_right _ (natCard_iso_self_pos G))

/-- **Müller's bound.** A graph `G` with `n` vertices and `e(G)` edges is edge-reconstructible if
`n * logb 2 n < e(G)`: then `2 * n ! < 2 ^ e(G)`, and Müller's theorem applies. -/
theorem isEdgeReconstructible_of_card_mul_logb_lt {G : SimpleGraph V}
    (h : (Nat.card V : ℝ) * Real.logb 2 (Nat.card V) < G.edgeSet.ncard) :
    G.IsEdgeReconstructible := by
  obtain hn | hn := le_or_gt (Nat.card V) 1
  · -- On at most one vertex, `G` has no edge.
    have := Finite.card_le_one_iff_subsingleton.1 hn
    rw [Subsingleton.elim G ⊥]
    exact isEdgeReconstructible_bot
  refine isEdgeReconstructible_of_two_mul_factorial_lt ?_
  set n := Nat.card V
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.logb 2 ((n : ℝ) ^ n) < G.edgeSet.ncard := by simpa only [Real.logb_pow] using h
  have hpow : ((n : ℝ) ^ n) < (2 : ℝ) ^ G.edgeSet.ncard := by
    simpa only [Real.rpow_natCast] using
      (Real.logb_lt_iff_lt_rpow one_lt_two (pow_pos hnR _)).mp hlog
  have hfac : 2 * n.factorial ≤ n ^ n :=
    calc 2 * n.factorial ≤ n * n ^ (n - 1) := Nat.mul_le_mul (by omega) n.factorial_le_pow_sub_one
      _ = n ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn.le]
  exact hfac.trans_lt (by exact_mod_cast hpow)

/-! ### Example -/

/-- The cycle `C₄` is edge-reconstructible: its four vertices and four edges satisfy Lovász's
condition `4 * 3 < 4 * 4`. -/
theorem isEdgeReconstructible_cycleGraph_four : (cycleGraph 4).IsEdgeReconstructible := by
  refine isEdgeReconstructible_of_card_mul_sub_one_lt ?_
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_cycleGraph (by norm_num),
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

end SimpleGraph
