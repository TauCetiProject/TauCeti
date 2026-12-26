/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.RootedTreeChain
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TransferCurrent

/-!
# The rooted-tree chain on triangles

The chain that moves the root of a spanning tree by the random walk of a network
(`TauCeti.ElectricalNetwork.rootedTreeWalk`), on networks with vertices `0, 1, 2`. The weight
flowing from the root `r` into the rooted tree `(0, {01, 02})` is
`∑_{T : treeStep T r 0 = {01, 02}} c(r, 0) w(T)`.

* On every triangle the flow from `r = 1` and `r = 2` is `c(r, 0) w({01, 02})`: only the tree
  `{01, 02}` itself moves to `{01, 02}`.
* On the unit triangle the flows from `0, 1, 2` are `0, 1, 1`, and add up to `2 = c(0) · 1`.
* On the triangle with `c(0, 1) = 1`, `c(1, 2) = 2`, `c(0, 2) = 3` and a loop `c(0, 0) = 5` the
  flows are `15, 3, 9`, and add up to `27 = 9 · 3 = c(0) w({01, 02})`. The loop is needed: the flows
  from the other two vertices add up to `12`.
* The weight `w(T)` alone, without the factor `c(r)`, is not stationary. On the triangle with
  `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3` and no loop, the inflow at `(0, {01, 02})` for this
  weight is `1 + 9/5`, while the weight of `{01, 02}` is `3`. So the product of the counting measure
  and the weighted uniform spanning tree is not invariant.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace TauCeti.Examples.ElectricalNetworkRootedTreeChain

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime ElectricalNetworkTransferCurrent

/-- Moving the root of the tree `{01, 12}` from `2` to `0` adds the edge `02` and deletes `01`, the
first edge of the path `0, 1, 2`. -/
theorem treeStep_two_zero :
    treeStep {s(0, 1), s(1, 2)} (2 : Fin 3) 0 = {s(0, 2), s(1, 2)} := by
  have hT : {s(0, 1), s(1, 2)} ∈ (⊤ : SimpleGraph (Fin 3)).spanningTrees := by
    rw [← rootedForests_singleton 1, mem_rootedForests_iff_card]
    refine ⟨by simp [insert_subset_iff], by decide, fun v => ⟨1, by simp, ?_⟩⟩
    fin_cases v
    · exact ((fromEdgeSet_adj _).2 ⟨by simp, by decide⟩).reachable
    · exact .rfl
    · exact ((fromEdgeSet_adj _).2 ⟨by simp, by decide⟩).reachable
  rw [treeStep_eq_insert_erase hT (w := 1) (by decide)
    ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (by decide), by decide⟩).reachable]
  decide

section Triangle

variable (N : ElectricalNetwork (Fin 3)) [DecidableRel N.graph.Adj]

/-- If `01` and `02` are edges, they form a spanning tree. -/
theorem star_mem_spanningTrees (h₁ : N.graph.Adj 0 1) (h₂ : N.graph.Adj 0 2) :
    {s(0, 1), s(0, 2)} ∈ N.graph.spanningTrees := by
  rw [← rootedForests_singleton 0, mem_rootedForests_iff_card]
  refine ⟨by simpa [insert_subset_iff] using ⟨N.cond_pos_of_adj h₁, N.cond_pos_of_adj h₂⟩,
    by decide, fun v => ⟨0, by simp, ?_⟩⟩
  fin_cases v
  · exact .rfl
  · exact ((fromEdgeSet_adj _).2 ⟨by simp, by decide⟩).reachable
  · exact ((fromEdgeSet_adj _).2 ⟨by simp, by decide⟩).reachable

/-- On a triangle, the weight flowing into `(0, {01, 02})` from a root `r ≠ 0` is
`c(r, 0) w({01, 02})`: only the tree `{01, 02}` itself moves to `{01, 02}`. -/
theorem sum_treeStep_of_ne_zero (h₁ : N.graph.Adj 0 1) (h₂ : N.graph.Adj 0 2) {r : Fin 3}
    (hr : r ≠ 0) :
    ∑ T ∈ N.graph.spanningTrees with treeStep T r 0 = {s(0, 1), s(0, 2)},
        N.cond r 0 * ∏ e ∈ T, N.edgeCond e =
      N.cond r 0 * (N.cond 0 1 * N.cond 0 2) := by
  classical
  have hrT : s(r, 0) ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := by
    revert r; decide
  -- Once `s(r, 0)` is deleted, no edge is left at `r`.
  have hside (u : Fin 3) : (fromEdgeSet (((({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))).erase
      s(r, 0) : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))))).Reachable r u ↔ u = r := by
    refine ⟨fun h => by_contra fun hu => ?_, fun h => h ▸ .rfl⟩
    obtain ⟨v, hv⟩ := mem_support_of_reachable (Ne.symm hu) h
    have hv' := ((fromEdgeSet_adj _).1 hv).1
    rw [mem_coe] at hv'
    clear hv h hu hrT
    revert r v
    decide
  rw [sum_filter_cond_mul_prod_edgeCond_treeStep N (star_mem_spanningTrees N h₁ h₂) hrT]
  simp_rw [hside]
  rw [filter_eq' univ r, ite_eq_left (mem_univ r), sum_singleton, N.symm, prod_pair (by decide),
    N.edgeCond_mk, N.edgeCond_mk]

/-- On a triangle, the weight flowing into `(0, {01, 02})` from the root `0` is that of the loop at
`0`, which moves no tree. -/
theorem sum_treeStep_zero (h₁ : N.graph.Adj 0 1) (h₂ : N.graph.Adj 0 2) :
    ∑ T ∈ N.graph.spanningTrees with treeStep T 0 0 = {s(0, 1), s(0, 2)},
        N.cond 0 0 * ∏ e ∈ T, N.edgeCond e =
      N.cond 0 0 * (N.cond 0 1 * N.cond 0 2) := by
  simp only [treeStep_self]
  rw [filter_eq', ite_eq_left (star_mem_spanningTrees N h₁ h₂), sum_singleton,
    prod_pair (by decide), N.edgeCond_mk, N.edgeCond_mk]

end Triangle

/-! ### Stationarity of the rooted weight -/

section Unit

variable [DecidableRel unitTriangle.graph.Adj]

/-- On the unit triangle, the weights flowing into `(0, {01, 02})` from the roots `0`, `1` and `2`
are `0`, `1` and `1`. -/
theorem sum_treeStep_unitTriangle (r : Fin 3) :
    ∑ T ∈ unitTriangle.graph.spanningTrees with treeStep T r 0 = {s(0, 1), s(0, 2)},
        unitTriangle.cond r 0 * ∏ e ∈ T, unitTriangle.edgeCond e = ![0, 1, 1] r := by
  have h₁ : unitTriangle.graph.Adj 0 1 := by simp [unitTriangle_cond]
  have h₂ : unitTriangle.graph.Adj 0 2 := by simp [unitTriangle_cond]
  by_cases hr : r = 0
  · subst hr
    rw [sum_treeStep_zero _ h₁ h₂]
    simp [unitTriangle_cond]
  · rw [sum_treeStep_of_ne_zero _ h₁ h₂ hr]
    fin_cases r <;> simp_all [unitTriangle_cond]

/-- On the unit triangle, the flows into `(0, {01, 02})` add up to `2 = c(0) w({01, 02})`. -/
theorem sum_sum_treeStep_unitTriangle :
    ∑ r, ∑ T ∈ unitTriangle.graph.spanningTrees with treeStep T r 0 = {s(0, 1), s(0, 2)},
        unitTriangle.cond r 0 * ∏ e ∈ T, unitTriangle.edgeCond e = 2 := by
  simp only [sum_treeStep_unitTriangle, Fin.sum_univ_three]
  norm_num

end Unit

/-- The triangle with `c(0, 1) = 1`, `c(1, 2) = 2`, `c(0, 2) = 3` and a loop `c(0, 0) = 5`. -/
noncomputable def loopTriangle : ElectricalNetwork (Fin 3) where
  cond i j := ![![5, 1, 3], ![1, 0, 2], ![3, 2, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the weighted triangle with a loop. -/
theorem loopTriangle_cond (i j : Fin 3) :
    loopTriangle.cond i j = ![![5, 1, 3], ![1, 0, 2], ![3, 2, 0]] i j :=
  (rfl)

section Loop

variable [DecidableRel loopTriangle.graph.Adj]

/-- On the weighted triangle with a loop of conductance `5` at `0`, the weights flowing into
`(0, {01, 02})` from the roots `0`, `1` and `2` are `15`, `3` and `9`. -/
theorem sum_treeStep_loopTriangle (r : Fin 3) :
    ∑ T ∈ loopTriangle.graph.spanningTrees with treeStep T r 0 = {s(0, 1), s(0, 2)},
        loopTriangle.cond r 0 * ∏ e ∈ T, loopTriangle.edgeCond e = ![15, 3, 9] r := by
  have h₁ : loopTriangle.graph.Adj 0 1 := by simp [loopTriangle_cond]
  have h₂ : loopTriangle.graph.Adj 0 2 := by simp [loopTriangle_cond]
  by_cases hr : r = 0
  · subst hr
    rw [sum_treeStep_zero _ h₁ h₂]
    norm_num [loopTriangle_cond]
  · rw [sum_treeStep_of_ne_zero _ h₁ h₂ hr]
    fin_cases r <;> simp_all [loopTriangle_cond]
    norm_num

/-- On the weighted triangle with a loop, the flows into `(0, {01, 02})` add up to
`c(0) w({01, 02}) = 9 · 3 = 27`; without the loop term `15` they would add up to `12`. -/
theorem sum_sum_treeStep_loopTriangle :
    ∑ r, ∑ T ∈ loopTriangle.graph.spanningTrees with treeStep T r 0 = {s(0, 1), s(0, 2)},
        loopTriangle.cond r 0 * ∏ e ∈ T, loopTriangle.edgeCond e = 27 ∧
      loopTriangle.weight 0 * ∏ e ∈ {s(0, 1), s(0, 2)}, loopTriangle.edgeCond e = 27 := by
  refine ⟨?_, ?_⟩
  · simp only [sum_treeStep_loopTriangle, Fin.sum_univ_three]
    norm_num
  · rw [prod_pair (by decide), weight_eq_sum, Fin.sum_univ_three]
    norm_num [loopTriangle_cond]

end Loop

/-! ### The weight of the tree alone is not stationary -/

/-- The weights of the vertices of the weighted triangle are `4`, `3` and `5`. -/
theorem weight_weightedTriangle (r : Fin 3) : weightedTriangle.weight r = ![4, 3, 5] r := by
  rw [weight_eq_sum, Fin.sum_univ_three]
  fin_cases r <;> norm_num [weightedTriangle_cond]

/-- **The factor `c(r)` is needed.** On the weighted triangle without a loop, let the rooted tree
`(r, T)` have weight `w(T)`, and move the root by the walk, from `r` to `0` with probability
`c(r, 0) / c(r)`. The weight flowing into `(0, {01, 02})` is `1 + 9/5`, not the weight `3` of
`{01, 02}`. -/
theorem sum_sum_treeStep_div_weight_weightedTriangle
    [DecidableRel weightedTriangle.graph.Adj] :
    ∑ r, ∑ T ∈ weightedTriangle.graph.spanningTrees with treeStep T r 0 = {s(0, 1), s(0, 2)},
        weightedTriangle.cond r 0 / weightedTriangle.weight r *
          ∏ e ∈ T, weightedTriangle.edgeCond e = 1 + 9 / 5 ∧
      ∏ e ∈ {s(0, 1), s(0, 2)}, weightedTriangle.edgeCond e = 3 := by
  have h₁ : weightedTriangle.graph.Adj 0 1 := by simp [weightedTriangle_cond]
  have h₂ : weightedTriangle.graph.Adj 0 2 := by simp [weightedTriangle_cond]
  refine ⟨?_, by rw [prod_pair (by decide)]; norm_num [weightedTriangle_cond]⟩
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  rw [Fin.sum_univ_three, sum_treeStep_zero _ h₁ h₂, sum_treeStep_of_ne_zero _ h₁ h₂ (by decide),
    sum_treeStep_of_ne_zero _ h₁ h₂ (by decide)]
  norm_num [weight_weightedTriangle, weightedTriangle_cond]

/-- On the weighted triangle, the counting measure on the root and an independent weighted uniform
spanning tree, that is, the weight `w(T)` of the rooted tree `(r, T)`, is not invariant under the
rooted-tree chain. -/
theorem not_invariant_rootedTreeWalk_count_prod_ust :
    ¬weightedTriangle.rootedTreeWalk.Invariant
      ((Measure.count : Measure (Fin 3)).prod weightedTriangle.ust) := by
  rw [invariant_rootedTreeWalk_prod_ust_iff _ weightedTriangle_preconnected,
    Kernel.invariant_iff_singleton]
  intro h
  have hpos (r : Fin 3) : 0 < weightedTriangle.weight r := by
    rw [weight_weightedTriangle]
    fin_cases r <;> norm_num
  -- The walk enters `0` from `1` with probability `1/3` and from `2` with probability `3/5`.
  have h0 := congrArg ENNReal.toReal (h 0)
  simp only [Measure.count_singleton, one_mul, tsum_fintype] at h0
  rw [ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, Fin.sum_univ_three] at h0
  simp only [toReal_walk_apply_singleton _ (hpos _), weight_weightedTriangle] at h0
  norm_num [weightedTriangle_cond] at h0

end TauCeti.Examples.ElectricalNetworkRootedTreeChain
