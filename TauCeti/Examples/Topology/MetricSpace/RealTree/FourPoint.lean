/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Instances.RatLemmas
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# The four-point condition with and without connectedness

By `TauCeti.isRealTree_iff_connectedSpace_and_fourPointCondition`, a metric space is a real tree if
and only if it is connected and satisfies the four-point condition.

* The finite sets of at least two real numbers and the rational line satisfy the four-point
  condition and are not connected, so they are not real trees. Any two points of the rational line
  have a midpoint, so the existence of midpoints does not replace connectedness.
* The empty space also satisfies the four-point condition. It is not a real tree, and it is excluded
  because a connected space is nonempty.
-/

public section

open Set

namespace TauCeti.Examples.RealTreeFourPoint

/-- A finite set with at least two real numbers, such as `{0, 1}` or `{0, 1, 2, 3}`, satisfies the
four-point condition but is not a real tree. -/
example {S : Set ℝ} (hS : S.Finite) (hS' : S.Nontrivial) :
    FourPointCondition S ∧ ¬ IsRealTree S := by
  have := hS.to_subtype
  have := nontrivial_coe_sort.2 hS'
  exact ⟨fourPointCondition_real.of_isometry isometry_subtypeVal,
    fun h ↦ h.infinite.not_finite inferInstance⟩

/-- The rational line satisfies the four-point condition, and any two of its points have a midpoint,
but it is not connected, so it is not a real tree. -/
example : FourPointCondition ℚ ∧
    (∀ x y : ℚ, ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2) ∧ ¬ IsRealTree ℚ := by
  refine ⟨fourPointCondition_real.of_isometry (.of_dist_eq Rat.dist_cast),
    fun x y ↦ ⟨(x + y) / 2, ?_⟩, fun h ↦ ?_⟩
  · have hl : (x : ℝ) - (x + y) / 2 = (x - y) / 2 := by ring
    have hr : ((x : ℝ) + y) / 2 - y = (x - y) / 2 := by ring
    simp [Rat.dist_eq, hl, hr, abs_div]
  · have := h.pathConnectedSpace
    exact not_subsingleton ℚ subsingleton_of_preconnected_totallyDisconnected

/-- The empty space satisfies the four-point condition and the two conditions on isometries and on
injective paths in the definition of a real tree. It is not a real tree, since it is empty. -/
example : FourPointCondition Empty ∧
    (∀ a b : Empty, ∃! f : Icc (0 : ℝ) (dist a b) → Empty, Isometry f ∧
      f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a ∧ f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) ∧
    (∀ (a b : Empty) (q : Path a b), Function.Injective q →
      ∀ f : Icc (0 : ℝ) (dist a b) → Empty, Isometry f → range q = range f) ∧
    ¬ IsRealTree Empty :=
  ⟨⟨fun x ↦ x.elim⟩, fun a ↦ a.elim, fun a ↦ a.elim, fun h ↦ h.nonempty.elim Empty.elim⟩

end TauCeti.Examples.RealTreeFourPoint
