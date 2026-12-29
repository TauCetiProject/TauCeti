/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Affine and non-affine maps from the unit interval

Give the unit interval `[0, 1] ⊆ ℝ` the convex-space structure of a convex subset of `ℝ`. The
reflection `unitInterval.symm`, `x ↦ 1 - x`, preserves convex combinations of two points, so it is
an affine self-map of this convex space (`Convex.isAffineMap_subtype_subtype_iff`). The square
`x ↦ x ^ 2`, as a map from `[0, 1]` to `ℝ`, is not affine: it sends the midpoint of `0` and `1`
to `1/4` rather than to `1/2` (`Convex.isAffineMap_subtype_iff`).
-/

public section

open Convexity Set

namespace TauCeti.Examples.ConvexSpaceModule

/-- The unit interval with the convex-space structure of a convex subset of `ℝ`. -/
noncomputable local instance instConvexSpaceIcc : ConvexSpace ℝ (Icc (0 : ℝ) 1) :=
  .subtype _ (convex_Icc 0 1).isConvexSet

/-- The reflection `unitInterval.symm`, `x ↦ 1 - x`, of the unit interval is an affine
self-map. -/
theorem isAffineMap_unitInterval_symm : IsAffineMap ℝ unitInterval.symm :=
  ((convex_Icc 0 1).isAffineMap_subtype_subtype_iff (convex_Icc 0 1)).2
    fun x y a b _ _ hab ↦ by
      simp only [unitInterval.coe_symm_eq, smul_eq_mul]
      linear_combination -hab

/-- The square `x ↦ x ^ 2`, as a map from the unit interval to `ℝ`, is not affine. -/
theorem not_isAffineMap_sq : ¬IsAffineMap ℝ fun x : Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ 2 := fun h ↦ by
  have := (convex_Icc (0 : ℝ) 1).isAffineMap_subtype_iff.1 h ⟨0, by simp⟩ ⟨1, by simp⟩ (1 / 2)
    (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

end TauCeti.Examples.ConvexSpaceModule
