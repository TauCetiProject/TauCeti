/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Decomposition
public import TauCeti.Combinatorics.Network.MinCost.Basic

/-!
# The negative-cycle criterion for minimum-cost flows

A feasible assignment `f` of prescribed excess has minimum cost exactly when its residual
network, the residual arrows of positive residual capacity, has no directed cycle of negative
residual cost. The bounds may be negative, the excess is arbitrary, and the arrow family may have
parallel arrows, antiparallel arrows and loops.

If such a cycle exists, augmenting `f` around it by its bottleneck keeps the bounds and the excess
and lowers the cost. Conversely, any other feasible assignment `g` of the same excess is the
residual update of `f` by the residual difference from `f` to `g`, a nonnegative residual
circulation bounded by the residual capacities of `f`. That circulation is a sum of positively
weighted residual cycles, each made of arrows of positive residual capacity, so the cost of `g`
exceeds the cost of `f` by a nonnegative combination of residual cycle costs.

## Main results

* `TauCeti.exists_flowCost_lt_of_isCycle`: cancelling a negative cycle decreases the cost.
* `TauCeti.isMinCost_iff_forall_isCycle`: the negative-cycle criterion.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI/UvA, version of
  March 23, 2017, §4.6, Proposition 4, pp. 71–72, for `s`–`t` flows of given value with
  nonnegative real costs.
-/

public section

namespace TauCeti

open Finset

variable {V : Type*} [Fintype V] {Q : V → V → Type*} [∀ x y, Fintype (Q x y)]
variable {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
variable {lo hi : Assignment Q K} {b : V → K}

/-- **Cycle cancelling.** Augmenting `f` around a negative-cost residual cycle of positive
residual capacities by its bottleneck preserves the bounds and excess and lowers the cost. -/
theorem exists_flowCost_lt_of_isCycle (c : Assignment Q K) (f : ExcessFlow lo hi b) {v : V}
    {C : ArrowWalk (ResidualHom Q) v v} (hC : C.IsCycle)
    (hpos : ∀ a ∈ C.arrows, 0 < residualCapacity lo hi f.val a.2.2)
    (hneg : walkWeight (residualCost c) C < 0) :
    ∃ g : ExcessFlow lo hi b, g.val = residualUpdate f.val
      (walkAssignment C (C.bottleneck (residualCapacity lo hi f.val) hC.arrows_ne_nil)) ∧
        flowCost c g.val < flowCost c f.val := by
  set ε := C.bottleneck (residualCapacity lo hi f.val) hC.arrows_ne_nil
  have hε : 0 < ε := ArrowWalk.lt_bottleneck_iff.2 hpos
  refine ⟨⟨residualUpdate f.val (walkAssignment C ε),
    residualUpdate_walkAssignment_mem_Icc f.mem_Icc hC.nodup_arrows hε.le
      fun _ ha ↦ ArrowWalk.bottleneck_le ha,
    funext fun v ↦ by rw [excessAt_residualUpdate_walkAssignment_self, f.excessAt_eq]⟩, rfl, ?_⟩
  rw [flowCost_residualUpdate, flowCost_walkAssignment]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos hneg hε)

/-- If every residual cycle of `f` along arrows of positive residual capacity has nonnegative
residual cost, then every assignment `g` with the same bounds and excess costs at least as much as
`f`. -/
private theorem flowCost_le_flowCost_of_forall_isCycle (c : Assignment Q K)
    (f g : ExcessFlow lo hi b)
    (hcyc : ∀ ⦃v : V⦄ (C : ArrowWalk (ResidualHom Q) v v), C.IsCycle →
      (∀ a ∈ C.arrows, 0 < residualCapacity lo hi f.val a.2.2) →
        0 ≤ walkWeight (residualCost c) C) :
    flowCost c f.val ≤ flowCost c g.val := by
  -- The residual difference from `f` to `g` updates `f` to `g`; it is a nonnegative residual
  -- circulation, hence a sum of positively weighted cycles.
  have hr := residualDifference_mem_Icc f.mem_Icc g.mem_Icc
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition hr.1
  have hpaths : D.paths = [] :=
    D.paths_eq_nil_iff.2 (isCirculation_residualDifference fun v ↦ by simp)
  have hsum := D.pathAssignment_add_cycleAssignment
  rw [D.pathAssignment_eq_zero_of_paths_eq_nil hpaths, zero_add] at hsum
  -- Each cycle of the decomposition runs along arrows where the residual difference, hence the
  -- residual capacity of `f`, is positive, so its residual cost is nonnegative.
  have hnonneg : 0 ≤ flowCost (residualCost c) (residualDifference f.val g.val) := by
    rw [← hsum, PathCycleDecomposition.cycleAssignment_def, flowCost_list_sum, List.map_map]
    refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
    rw [Function.comp_apply, WeightedClosedWalk.assignment_def, flowCost_walkAssignment]
    refine mul_nonneg (hcyc C.walk (D.isCycle_walk C hC) fun a ha ↦ ?_)
      (D.weight_pos_of_mem_cycles C hC).le
    exact (D.pos_of_mem_arrows_of_mem_cycles hC ha).trans_le (hr.2 _ _ a.2.2)
  calc flowCost c f.val
      ≤ flowCost c f.val + flowCost (residualCost c) (residualDifference f.val g.val) :=
        le_add_of_nonneg_right hnonneg
    _ = flowCost c g.val := by
        rw [← flowCost_residualUpdate, residualUpdate_residualDifference]

/-- **The negative-cycle criterion.** A feasible assignment `f` of prescribed excess has minimum
cost if and only if every directed cycle of residual arrows of positive residual capacity has
nonnegative residual cost. -/
theorem isMinCost_iff_forall_isCycle (c : Assignment Q K) (f : ExcessFlow lo hi b) :
    IsMinCost c f ↔ ∀ ⦃v : V⦄ (C : ArrowWalk (ResidualHom Q) v v), C.IsCycle →
      (∀ a ∈ C.arrows, 0 < residualCapacity lo hi f.val a.2.2) →
        0 ≤ walkWeight (residualCost c) C := by
  refine ⟨fun hf v C hC hpos ↦ le_of_not_gt fun hneg ↦ ?_,
    fun hcyc ↦ isMinCost_def.2 fun g ↦ flowCost_le_flowCost_of_forall_isCycle c f g hcyc⟩
  obtain ⟨g, -, hg⟩ := exists_flowCost_lt_of_isCycle c f hC hpos hneg
  exact (isMinCost_def.1 hf g).not_gt hg

end TauCeti
