/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# The four-point condition without connectedness or points

By `TauCeti.isRealTree_iff_fourPointCondition`, a nonempty geodesic space is a real tree if and only
if it satisfies the four-point condition. Here are two kinds of spaces that satisfy the four-point
condition and are not real trees: the finite sets of at least two real numbers, which are not
geodesic, and the empty space.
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
