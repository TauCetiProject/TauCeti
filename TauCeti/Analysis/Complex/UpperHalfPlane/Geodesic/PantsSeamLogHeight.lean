/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Algebraic logarithmic height of a pants seam

In a normalized lift to the upper half-plane, the cuff lies on the imaginary axis, the axis of
a nontrivial `dilation s`. The neighboring boundary geodesic is the axis of a hyperbolic
`X = !![a, b; c, d]` in `SL(2, ℝ)`. The seam is the common perpendicular between these axes.
When `b * c < 0`, the expected height of its foot on the imaginary axis is `√(-b / c)`.

This file proves only the matrix identities for the coordinate `log (-b / c) / 2`.
When `b * c < 0`, its exponential is the positive square root `√(-b / c)`.
The trace inequalities in
`Matrix.SpecialLinearGroup.off_diag_mul_neg_of_trace_nonneg_of_trace_dilation_mul_nonpos`
ensure this sign. Conjugation by `dilation t` adds the signed arclength `t` to the log height
whenever both off-diagonal entries are nonzero.

In `TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.CommonPerpendicular`,
`TauCeti.UpperHalfPlane.exists_commonPerpendicular_imaginaryAxis_im_eq_matrix_iff`
characterizes the realized foot heights on the imaginary axis for a geodesic whose two finite
ideal endpoints are fixed by a real invertible matrix with off-diagonal entries of opposite signs.

## Main declarations

* `TauCeti.UpperHalfPlane.pantsSeamLogHeight` defines the algebraic log coordinate from the
  entry ratio, with defining equation `pantsSeamLogHeight_def`.
* `TauCeti.UpperHalfPlane.exp_pantsSeamLogHeight` recovers the square-root height.
* `TauCeti.UpperHalfPlane.pantsSeamLogHeight_neg` and `pantsSeamLogHeight_inv` give invariance
  under negation and inversion.
* `TauCeti.UpperHalfPlane.pantsSeamLogHeight_dilation_conj` gives the change in log height.

The common-foot formula `√(-b / c)` in the public low-dimensional topology formalization motivates
the coordinate.
[Common-foot formula](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/HyperbolicCommonFootParameter.lean#L72-L88),
[Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

noncomputable section

open Matrix.SpecialLinearGroup (coe_neg dilation dilation_conj_apply_zero_one
  dilation_conj_apply_one_zero inv_apply_zero_one inv_apply_one_zero)
open scoped MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- The coordinate `log (-b / c) / 2` for `X = !![a, b; c, d]`. It represents the logarithm
of the positive height `√(-b / c)` exactly when `b * c < 0`. -/
def pantsSeamLogHeight (X : SL(2, ℝ)) : ℝ :=
  Real.log (-X 0 1 / X 1 0) / 2

theorem pantsSeamLogHeight_def (X : SL(2, ℝ)) :
    pantsSeamLogHeight X = Real.log (-X 0 1 / X 1 0) / 2 :=
  (rfl)

/-- The exponential of the seam log height is the square root of the entry ratio when the
off-diagonal entries have opposite signs. -/
theorem exp_pantsSeamLogHeight {X : SL(2, ℝ)} (hX : X 0 1 * X 1 0 < 0) :
    Real.exp (pantsSeamLogHeight X) = √(-X 0 1 / X 1 0) := by
  have hratio : 0 < -X 0 1 / X 1 0 := by
    rwa [div_pos_iff, ← mul_pos_iff, neg_mul, neg_pos]
  rw [pantsSeamLogHeight_def, Real.exp_half, Real.exp_log hratio]

/-- Negating the matrix preserves its seam log height. -/
@[simp]
theorem pantsSeamLogHeight_neg (X : SL(2, ℝ)) :
    pantsSeamLogHeight (-X) = pantsSeamLogHeight X := by
  simp only [pantsSeamLogHeight_def, coe_neg, Matrix.neg_apply, neg_div_neg_eq]

/-- Inverting the matrix preserves its seam log height. -/
@[simp]
theorem pantsSeamLogHeight_inv (X : SL(2, ℝ)) :
    pantsSeamLogHeight X⁻¹ = pantsSeamLogHeight X := by
  simp only [pantsSeamLogHeight_def, inv_apply_zero_one, inv_apply_one_zero, neg_div_neg_eq]

/-- Conjugation by `dilation t` adds `t` to the log height when both off-diagonal entries
are nonzero. -/
@[simp]
theorem pantsSeamLogHeight_dilation_conj (t : ℝ) (X : SL(2, ℝ))
    (h01 : X 0 1 ≠ 0) (h10 : X 1 0 ≠ 0) :
    pantsSeamLogHeight (dilation t * X * dilation (-t)) = pantsSeamLogHeight X + t := by
  simp only [pantsSeamLogHeight_def, dilation_conj_apply_zero_one, dilation_conj_apply_one_zero]
  rw [← mul_neg, mul_div_mul_comm, ← Real.exp_sub,
    Real.log_mul (Real.exp_ne_zero _) (div_ne_zero (neg_ne_zero.mpr h01) h10), Real.log_exp]
  ring

end TauCeti.UpperHalfPlane
