/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Chart.Basic

/-!
# The coordinate motions at a point as a linear family of fields

The field `TauCeti.bumpChartField x ρ v` is the constant vector `v` of the model space, cut off by
the bump function `ρ` and read in the chart at `x`. This file treats these fields as a family
indexed by `v`. The family is linear in `v`, so its value at a point `z` is a continuous linear map
`TauCeti.bumpChartFieldL x ρ z : E →L[ℝ] T_z M`. A family given in this form satisfies the linearity
hypothesis of `TauCeti.IsEhresmannConnection.contMDiff_horizontalLiftField_clm`, about horizontal
lifts. For `z` near `x`, the member of the family whose vector is the coordinate difference of `z`
and `x` moves `x` to `z` in time one (`TauCeti.maximalIntegralCurve_bumpChartField_extChartAt_sub`),
so the family moves `x` to every nearby point.

## Main definitions

* `TauCeti.bumpChartFieldL`: the continuous linear map `v ↦ bumpChartField x ρ v z`.

## Main results

* `TauCeti.bumpChartField_add`, `TauCeti.bumpChartField_smul`: the family is linear in `v`.
* `TauCeti.maximalIntegralCurve_bumpChartField_extChartAt_sub`: the coordinate field in the
  direction from `x` to `z` moves `x` to `z` in time one.
-/

public section

noncomputable section

open Metric
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {x : M}

variable [FiniteDimensional ℝ E] {ρ : ContDiffBump (extChartAt I x x)}

/-- The cut-off field `bumpChartField x ρ v` is additive in `v`. -/
@[simp]
theorem bumpChartField_add (v w : E) (z : M) :
    bumpChartField x ρ (v + w) z = bumpChartField x ρ v z + bumpChartField x ρ w z := by
  rw [bumpChartField_def, bumpChartField_def, bumpChartField_def]
  -- `TangentSpace 𝓘(ℝ, E) p` is `E` by definition, so `p ↦ ρ p • v` is a vector field on `E`.
  exact (congrArg (chartField x · z) (funext fun p ↦ smul_add (ρ p) v w)).trans
    (chartField_add _ _ z)

/-- The cut-off field `bumpChartField x ρ v` is homogeneous in `v`. -/
@[simp]
theorem bumpChartField_smul (c : ℝ) (v : E) (z : M) :
    bumpChartField x ρ (c • v) z = c • bumpChartField x ρ v z := by
  rw [bumpChartField_def, bumpChartField_def]
  -- `TangentSpace 𝓘(ℝ, E) p` is `E` by definition, so `p ↦ ρ p • v` is a vector field on `E`.
  exact (congrArg (chartField x · z) (funext fun p ↦ smul_comm (ρ p) c v)).trans
    (chartField_const_smul c _ z)

variable (x ρ) in
/-- The value at `z` of the cut-off field `bumpChartField x ρ v`, as a continuous linear map of the
vector `v`. -/
def bumpChartFieldL (z : M) : E →L[ℝ] TangentSpace I z :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ bumpChartField x ρ v z
      map_add' := fun v w ↦ bumpChartField_add v w z
      map_smul' := fun c v ↦ bumpChartField_smul c v z }

@[simp]
theorem bumpChartFieldL_apply (z : M) (v : E) :
    bumpChartFieldL x ρ z v = bumpChartField x ρ v z :=
  (rfl)

/-- The cut-off field `bumpChartField x ρ v` vanishes for `v = 0`. -/
@[simp]
theorem bumpChartField_zero (z : M) : bumpChartField x ρ 0 z = 0 := by
  simpa only [bumpChartFieldL_apply] using map_zero (bumpChartFieldL x ρ z)

/-- The cut-off field `bumpChartField x ρ v` commutes with negation of `v`. -/
@[simp]
theorem bumpChartField_neg (v : E) (z : M) :
    bumpChartField x ρ (-v) z = -bumpChartField x ρ v z := by
  simpa only [bumpChartFieldL_apply] using map_neg (bumpChartFieldL x ρ z) v

/-- The cut-off field `bumpChartField x ρ v` commutes with subtraction in `v`. -/
@[simp]
theorem bumpChartField_sub (v w : E) (z : M) :
    bumpChartField x ρ (v - w) z = bumpChartField x ρ v z - bumpChartField x ρ w z := by
  simpa only [bumpChartFieldL_apply] using map_sub (bumpChartFieldL x ρ z) v w

/-- For `z` in the chart at `x` with coordinates in the inner ball of `ρ`, the cut-off field in the
direction of the coordinate difference of `z` and `x` moves `x` to `z` in time one. -/
theorem maximalIntegralCurve_bumpChartField_extChartAt_sub [T2Space M] [BoundarylessManifold I M]
    [IsManifold I 2 M] (hρ : closedBall (extChartAt I x x) ρ.rOut ⊆ (extChartAt I x).target) {z : M}
    (hz : z ∈ (extChartAt I x).source)
    (hzρ : extChartAt I x z ∈ ball (extChartAt I x x) ρ.rIn) :
    maximalIntegralCurve (bumpChartField x ρ (extChartAt I x z - extChartAt I x x)) x 1 = z := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  have h := maximalIntegralCurve_bumpChartField_extChartAt_symm
    (extChartAt I x z - extChartAt I x x) (m := 1) (n := 2) le_rfl
    (by rw [WithTop.coe_one, one_add_one_eq_two]) hρ (c := extChartAt I x x) (t := 1)
    (by simpa only [sub_self, norm_zero, abs_one, one_mul, zero_add] using mem_ball_iff_norm.1 hzρ)
  rwa [(extChartAt I x).left_inv (mem_extChartAt_source x), one_smul, add_sub_cancel,
    (extChartAt I x).left_inv hz] at h

end TauCeti
