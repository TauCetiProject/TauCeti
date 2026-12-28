/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Topology.MetricSpace.RealTree.Star
import TauCeti.Topology.MetricSpace.RealTree.FourPoint
import TauCeti.Topology.MetricSpace.RealTree.Median

/-!
# Most recent common ancestors in the unit interval and in star trees

* In `[0, 1]` rooted at `0`, the ancestral order is the usual order and the most recent common
  ancestor of `a` and `b` is `min a b`. Rooted at `1 / 2`, that of `0` and `1` is `1 / 2`.
* In a star tree, two leaves on different arms have the centre as their most recent common ancestor
  when the tree is rooted at the centre, and also when it is rooted at a leaf on a third arm.
* The three leaves of the tripod alone, without the arms, form a space that satisfies the four-point
  condition, but they have no median in it. So the existence of a median needs more than the
  four-point condition.
-/

public section

open Set unitInterval
open scoped NNReal
open TauCeti.Examples.StarTree (unitLeaf dist_unitLeaf)

namespace TauCeti.Examples.RealTreeMedian

/-! ### The unit interval -/

/-- In `[0, 1]` rooted at `0`, the ancestral order is the usual order. -/
example (a b : I) : RealTree.IsAncestor 0 a b ↔ a ≤ b := by
  rw [RealTree.isAncestor_iff, Real.treeSegment_subtype_eq_uIcc, uIcc_of_le nonneg', mem_Icc]
  exact and_iff_right nonneg'

/-- In `[0, 1]` rooted at `0`, the most recent common ancestor of `a` and `b` is `min a b`. -/
example (a b : I) : treeSegment 0 a ∩ treeSegment 0 b = treeSegment 0 (min a b) := by
  simp only [Real.treeSegment_subtype_eq_uIcc, uIcc_of_le (nonneg' : (0 : I) ≤ _), Icc_inter_Icc,
    sup_idem]

/-- In `[0, 1]` rooted at `1 / 2`, the most recent common ancestor of `0` and `1` is `1 / 2`. -/
example : treeSegment half 0 ∩ treeSegment half 1 = treeSegment half half :=
  fourPointCondition_real.of_isometry isometry_subtypeVal |>.treeSegment_inter_treeSegment_eq
    (left_mem_treeSegment _ _) (left_mem_treeSegment _ _) <| by
      rw [Real.treeSegment_subtype_eq_uIcc, uIcc_of_le nonneg']
      exact ⟨nonneg', le_one'⟩

/-! ### Star trees -/

variable {ι : Type*} {ℓ : ι → ℝ≥0}

/-- In a star tree rooted at its centre, the most recent common ancestor of two leaves on different
arms is the centre. -/
example {i j : ι} (h : i ≠ j) :
    treeSegment (.center ℓ) (.leaf ℓ i) ∩ treeSegment (.center ℓ) (.leaf ℓ j) =
      treeSegment (.center ℓ) (StarTree.center ℓ) :=
  (isRealTree_starTree ℓ).treeSegment_inter_treeSegment_eq_iff.2
    ⟨⟨left_mem_treeSegment _ _, left_mem_treeSegment _ _⟩,
      StarTree.center_mem_treeSegment_leaf_leaf h⟩

/-- In a star tree rooted at a leaf, the most recent common ancestor of two other leaves, on
different arms, is the centre. -/
example {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    treeSegment (.leaf ℓ i) (.leaf ℓ j) ∩ treeSegment (.leaf ℓ i) (.leaf ℓ k) =
      treeSegment (.leaf ℓ i) (StarTree.center ℓ) :=
  (isRealTree_starTree ℓ).treeSegment_inter_treeSegment_eq_iff.2
    ⟨⟨StarTree.center_mem_treeSegment_leaf_leaf hij,
      StarTree.center_mem_treeSegment_leaf_leaf hik⟩,
      StarTree.center_mem_treeSegment_leaf_leaf hjk⟩

/-- The set of the three leaves of the tripod satisfies the four-point condition, but these three
points have no median in this set. So the four-point condition alone does not give the existence of
a median. -/
example : FourPointCondition (range (unitLeaf (ι := Fin 3))) ∧
    ¬ ∃ c : range (unitLeaf (ι := Fin 3)),
      c ∈ treeSegment ⟨_, mem_range_self 0⟩ ⟨_, mem_range_self 1⟩ ∩
        treeSegment ⟨_, mem_range_self 0⟩ ⟨_, mem_range_self 2⟩ ∩
        treeSegment ⟨_, mem_range_self 1⟩ ⟨_, mem_range_self 2⟩ := by
  refine ⟨(StarTree.fourPointCondition _).of_isometry isometry_subtypeVal, ?_⟩
  rintro ⟨⟨_, c, rfl⟩, ⟨h01, h02⟩, h12⟩
  simp only [mem_treeSegment, Subtype.dist_eq] at h01 h02 h12
  fin_cases c <;> norm_num [dist_unitLeaf] at *

end TauCeti.Examples.RealTreeMedian
