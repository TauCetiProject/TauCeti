/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Combinatorics.SimpleGraph.Reconstruction.NashWilliams
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Lovász's and Müller's edge reconstruction theorems

A graph `G` on a finite vertex type `V` with `n` vertices and `m = e(G)` edges is
edge-reconstructible if it has many edges. Both criteria of Nash-Williams apply with `F = ⊥`, the
edgeless graph on `V`.

*Lovász.* If `n * (n - 1) < 4 * m`, then for every graph `H` with `m` edges and every permutation
`σ` of `V`, the graphs `G` and `H.comap σ` together have more than `n.choose 2` edges, so they share
an edge. Hence `arrowCount G H ⊥ = 0` for every graph `H` edge-hypomorphic to `G`, and the first
criterion applies.

*Müller.* Every permutation of `V` is a labelled copy of `⊥` in `G`, so
`G.labelledCopyCount ⊥ = n !`. If `2 * n ! < 2 ^ m`, then the second criterion applies, since `G`
has at least one automorphism.

*Logarithmic form.* If `n * logb 2 n < m` and `n ≥ 2`, then `n ^ n < 2 ^ m`, and
`2 * n ! ≤ n ^ n`, so Müller's condition holds. If `n ≤ 1`, then `G` has no edge.

## Main statements

* `SimpleGraph.arrowCount_bot_eq_zero`: `arrowCount G H ⊥ = 0` when
  `n * (n - 1) < 2 * (e(G) + e(H))`.
* `SimpleGraph.isEdgeReconstructible_of_card_mul_sub_one_lt`: **Lovász's theorem**, a graph with
  `n * (n - 1) < 4 * e(G)` is edge-reconstructible.
* `SimpleGraph.isEdgeReconstructible_of_two_mul_factorial_lt`: **Müller's theorem**, a graph with
  `2 * n ! < 2 ^ e(G)` is edge-reconstructible.
* `SimpleGraph.isEdgeReconstructible_of_card_mul_logb_lt`: a graph with `n * logb 2 n < e(G)` is
  edge-reconstructible.

## References

* J. A. Bondy, U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer, 2008,
  §2.7, Corollary 2.28.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- If two graphs on `n` vertices have more than `n.choose 2` edges together, that is,
`n * (n - 1) < 2 * (e(G) + e(H))`, then every permutation `σ` of the vertices carries an edge of
`G` onto an edge of `H`, so `arrowCount G H ⊥ = 0`. -/
theorem arrowCount_bot_eq_zero {G H : SimpleGraph V}
    (h : Fintype.card V * (Fintype.card V - 1) < 2 * (G.edgeSet.ncard + H.edgeSet.ncard)) :
    arrowCount G H ⊥ = 0 := by
  classical
  refine arrowCount_eq_zero_iff.2 fun σ hσ => ?_
  -- The graph `H.comap σ` is isomorphic to `H`, so it has `e(H)` edges.
  have hX : (H.comap σ).edgeSet.ncard = H.edgeSet.ncard :=
    Set.ncard_congr' (Iso.comap σ H).mapEdgeSet
  have hsup := (G ⊔ H.comap σ).card_edgeFinset_le_card_choose_two
  rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_sup, Nat.choose_two_right] at hsup
  have hunion := Set.ncard_union_add_ncard_inter G.edgeSet (H.comap σ).edgeSet
  rw [← edgeSet_inf, hσ, edgeSet_bot, Set.ncard_empty, hX] at hunion
  generalize Fintype.card V * (Fintype.card V - 1) = k at h hsup
  omega

/-- **Lovász's theorem.** A graph `G` with `n` vertices and `e(G)` edges is edge-reconstructible if
`n * (n - 1) < 4 * e(G)`, that is, if `G` has more than half of the `n.choose 2` possible edges. -/
theorem isEdgeReconstructible_of_card_mul_sub_one_lt {G : SimpleGraph V}
    (h : Fintype.card V * (Fintype.card V - 1) < 4 * G.edgeSet.ncard) :
    G.IsEdgeReconstructible := by
  refine isEdgeReconstructible_of_forall_arrowCount_eq bot_le fun H hH => ?_
  have hm := hH.ncard_edgeSet_eq
  rw [arrowCount_bot_eq_zero (by omega), arrowCount_bot_eq_zero (by omega)]

/-- **Müller's theorem.** A graph `G` with `n` vertices and `e(G)` edges is edge-reconstructible if
`2 * n ! < 2 ^ e(G)`. -/
theorem isEdgeReconstructible_of_two_mul_factorial_lt {G : SimpleGraph V}
    (h : 2 * (Fintype.card V).factorial < 2 ^ G.edgeSet.ncard) :
    G.IsEdgeReconstructible := by
  classical
  refine isEdgeReconstructible_of_two_mul_labelledCopyCount_lt bot_le ?_
  -- Every permutation of the vertices is a labelled copy of `⊥` in `G`.
  have hbot : G.labelledCopyCount (⊥ : SimpleGraph V) = (Fintype.card V).factorial := by
    rw [labelledCopyCount_eq_natCard_perm,
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => bot_le), Nat.card_eq_fintype_card,
      Fintype.card_perm]
  rw [hbot, edgeSet_bot, Set.ncard_empty, Nat.sub_zero]
  exact h.trans_le (Nat.le_mul_of_pos_right _ (natCard_iso_self_pos G))

/-- A graph `G` with `n` vertices and `e(G)` edges is edge-reconstructible if
`n * logb 2 n < e(G)`: then `2 * n ! < 2 ^ e(G)`, and Müller's theorem applies. -/
theorem isEdgeReconstructible_of_card_mul_logb_lt {G : SimpleGraph V}
    (h : (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V) < G.edgeSet.ncard) :
    G.IsEdgeReconstructible := by
  obtain hn | hn := le_or_gt (Fintype.card V) 1
  · -- On at most one vertex, `G` has no edge.
    have := Fintype.card_le_one_iff_subsingleton.1 hn
    have hG : G = ⊥ := by
      ext a b
      exact iff_of_false (fun hab => hab.ne (Subsingleton.elim a b)) (bot_adj a b).1
    rw [hG]
    exact isEdgeReconstructible_bot
  refine isEdgeReconstructible_of_two_mul_factorial_lt ?_
  set n := Fintype.card V
  have hpow : ((n : ℝ) ^ n) < (2 : ℝ) ^ G.edgeSet.ncard := by
    calc ((n : ℝ) ^ n) = ((2 : ℝ) ^ Real.logb 2 n) ^ (n : ℝ) := by
          rw [Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast (by omega : 0 < n)),
            Real.rpow_natCast]
      _ = (2 : ℝ) ^ (n * Real.logb 2 n) := by rw [← Real.rpow_mul zero_le_two, mul_comm]
      _ < (2 : ℝ) ^ (G.edgeSet.ncard : ℝ) := (Real.rpow_lt_rpow_left_iff one_lt_two).2 h
      _ = (2 : ℝ) ^ G.edgeSet.ncard := Real.rpow_natCast _ _
  -- `n ! = n.descFactorial (n - 1) ≤ n ^ (n - 1)`, so `2 * n ! ≤ n * n ^ (n - 1) = n ^ n`.
  have hfac : 2 * n.factorial ≤ n ^ n := by
    calc 2 * n.factorial = 2 * n.descFactorial (n - 1) := by
          rw [← Nat.factorial_mul_descFactorial (Nat.sub_le n 1), Nat.sub_sub_self hn.le,
            Nat.factorial_one, one_mul]
      _ ≤ n * n ^ (n - 1) := Nat.mul_le_mul (by omega) (Nat.descFactorial_le_pow _ _)
      _ = n ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn.le]
  exact hfac.trans_lt (by exact_mod_cast hpow)

end SimpleGraph
