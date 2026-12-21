/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Nearest-point projection onto the imaginary axis

The nearest point to `z : ℍ` on the imaginary axis has height `‖(z : ℂ)‖`. In the
formula for the hyperbolic cosine of the distance, the excess over the value at this
height is a square divided by a positive denominator.

The reverse triangle inequality bounds the Euclidean distance between the projections,
and the projected heights are at least the original heights. The vertical distance formula
then gives the contraction of the arclength coordinate.

## Main declarations

* `UpperHalfPlane.imaginaryAxisProjection` sends `z` to `i ‖(z : ℂ)‖`.
* `UpperHalfPlane.dist_imaginaryAxisProjection_le` gives the minimizing property.
* `UpperHalfPlane.dist_eq_dist_imaginaryAxisProjection_iff` characterizes equality.
* `UpperHalfPlane.dist_imaginaryAxisProjection` computes the distance to the axis.
* `UpperHalfPlane.lipschitzWith_log_norm` gives the contraction of the projected
  arclength coordinate.

## References

* Imayoshi and Taniguchi, *An Introduction to Teichmüller Spaces*, Chapter 3, §3.1.
* The authors of `lean-low-dimensional-topology` provide the point-to-line distance calculation
  and the projection and contraction formulas.
  [PointLineFormulas.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Metric/PointLineFormulas.lean#L19-L51),
  [VerticalAxisProjection.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Metric/VerticalAxisProjection.lean#L20-L65),
  [Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

noncomputable section

namespace UpperHalfPlane

/-- The nearest point to `z` on the imaginary axis, at height `‖(z : ℂ)‖`. -/
def imaginaryAxisProjection (z : ℍ) : ℍ :=
  mk ⟨0, ‖(z : ℂ)‖⟩ (norm_pos_iff.mpr z.ne_zero)

@[simp]
theorem re_imaginaryAxisProjection (z : ℍ) : z.imaginaryAxisProjection.re = 0 := by
  simp [imaginaryAxisProjection]

@[simp]
theorem im_imaginaryAxisProjection (z : ℍ) : z.imaginaryAxisProjection.im = ‖(z : ℂ)‖ := by
  simp [imaginaryAxisProjection]

/-- The hyperbolic cosine of the distance to an axis point equals its minimum plus the
squared height difference divided by twice the product of the heights. -/
private theorem cosh_dist_of_re_eq_zero (z : ℍ) {w : ℍ} (hw : w.re = 0) :
    Real.cosh (dist z w) =
      ‖(z : ℂ)‖ / z.im + (w.im - ‖(z : ℂ)‖) ^ 2 / (2 * z.im * w.im) := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    simpa only [coe_re, coe_im] using (sub_eq_iff_eq_add.mp
      (Complex.sq_norm_sub_sq_im (z : ℂ))).symm
  rw [cosh_dist', hw, sub_zero, hnorm]
  field_simp [z.im_ne_zero, w.im_ne_zero]
  ring

private theorem cosh_dist_imaginaryAxisProjection (z : ℍ) :
    Real.cosh (dist z z.imaginaryAxisProjection) = ‖(z : ℂ)‖ / z.im := by
  simpa using cosh_dist_of_re_eq_zero z (re_imaginaryAxisProjection z)

/-- The imaginary-axis projection minimizes the distance to `z` among points on the axis. -/
theorem dist_imaginaryAxisProjection_le (z : ℍ) {w : ℍ} (hw : w.re = 0) :
    dist z z.imaginaryAxisProjection ≤ dist z w := by
  apply (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mp
  rw [cosh_dist_imaginaryAxisProjection, cosh_dist_of_re_eq_zero z hw]
  exact le_add_of_nonneg_right (by positivity)

/-- An imaginary-axis point is at the minimum distance exactly when it is the projection. -/
theorem dist_eq_dist_imaginaryAxisProjection_iff (z : ℍ) {w : ℍ} (hw : w.re = 0) :
    dist z w = dist z z.imaginaryAxisProjection ↔ w = z.imaginaryAxisProjection := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hgap := congrArg Real.cosh h
  rw [cosh_dist_of_re_eq_zero z hw, cosh_dist_imaginaryAxisProjection, add_eq_left] at hgap
  have hden : 2 * z.im * w.im ≠ 0 := by positivity
  apply ext_re_im (hw.trans z.re_imaginaryAxisProjection.symm)
  simpa [hden, sub_eq_zero] using hgap

/-- The hyperbolic distance from `z` to the imaginary axis. -/
theorem dist_imaginaryAxisProjection (z : ℍ) :
    dist z z.imaginaryAxisProjection = Real.arsinh (|z.re| / z.im) := by
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (Real.arsinh_nonneg_iff.mpr (by positivity))
  rw [cosh_dist_imaginaryAxisProjection, Real.cosh_arsinh, eq_comm,
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow, sq_abs]
  field_simp [z.im_ne_zero]
  simpa only [coe_re, coe_im, add_comm] using
    (sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_im (z : ℂ))).symm

private theorem dist_imaginaryAxisProjection_le_dist (z w : ℍ) :
    dist z.imaginaryAxisProjection w.imaginaryAxisProjection ≤ dist z w := by
  have hre : ((z.imaginaryAxisProjection : ℂ) - (w.imaginaryAxisProjection : ℂ)).re = 0 := by
    simp
  have hnorm := (Complex.abs_im_eq_norm.mpr hre).symm
  simp only [Complex.sub_im, coe_im, im_imaginaryAxisProjection] at hnorm
  apply (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mp
  simp only [cosh_dist, Complex.dist_eq, im_imaginaryAxisProjection, hnorm]
  gcongr
  · exact abs_norm_sub_norm_le (z : ℂ) (w : ℂ)
  · exact Complex.im_le_norm (z : ℂ)
  · exact Complex.im_le_norm (w : ℂ)

/-- The arclength coordinate of the imaginary-axis projection is 1-Lipschitz. -/
theorem lipschitzWith_log_norm : LipschitzWith 1 (fun z : ℍ ↦ Real.log ‖(z : ℂ)‖) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  have haxis := dist_of_re_eq (z.re_imaginaryAxisProjection.trans w.re_imaginaryAxisProjection.symm)
  simpa only [haxis, im_imaginaryAxisProjection, NNReal.coe_one, one_mul] using
    dist_imaginaryAxisProjection_le_dist z w

end UpperHalfPlane
