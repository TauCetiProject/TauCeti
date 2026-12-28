/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Nearest-point projection onto the imaginary axis

The unique point on the imaginary axis closest to `z : ℍ` is `i‖(z : ℂ)‖`, at hyperbolic
distance `arsinh (|z.re| / z.im)`. Both the projection and its arclength coordinate
`log ‖(z : ℂ)‖` are 1-Lipschitz. In collar length estimates, after moving a lifted cuff
to the imaginary axis, these results give the distance to the cuff and bound the arclength
displacement between projected endpoints by the length of the curve joining them.

## Main declarations

* `UpperHalfPlane.imaginaryAxisProjection` and `UpperHalfPlane.coe_imaginaryAxisProjection`
  give the projection `z ↦ i‖(z : ℂ)‖`.
* `UpperHalfPlane.imaginaryAxisProjection_eq_self_iff` characterizes the fixed points of the
  projection, and `UpperHalfPlane.imaginaryAxisProjection_imaginaryAxisProjection` gives its
  idempotence.
* `UpperHalfPlane.cosh_dist_of_re_eq_zero` and `UpperHalfPlane.cosh_dist_imaginaryAxisProjection`
  compute the hyperbolic cosine of the distance to an axis point and to the projection.
* `UpperHalfPlane.dist_imaginaryAxisProjection_le` gives the minimizing property.
* `UpperHalfPlane.dist_eq_dist_imaginaryAxisProjection_iff` characterizes equality.
* `UpperHalfPlane.dist_imaginaryAxisProjection` computes the distance to the axis.
* `TauCeti.UpperHalfPlane.lipschitzWith_imaginaryAxisProjection` and
  `TauCeti.UpperHalfPlane.lipschitzWith_log_norm` give the 1-Lipschitz bounds for the projection
  and its arclength coordinate.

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

open scoped UpperHalfPlane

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

/-- The complex coordinate of the imaginary-axis projection. -/
@[simp]
theorem coe_imaginaryAxisProjection (z : ℍ) :
    (z.imaginaryAxisProjection : ℂ) = (‖(z : ℂ)‖ : ℂ) * Complex.I := by
  rw [imaginaryAxisProjection, coe_mk, Complex.mk_eq_add_mul_I, Complex.ofReal_zero, zero_add]

/-- The projection fixes a point exactly when the point lies on the imaginary axis. -/
@[simp]
theorem imaginaryAxisProjection_eq_self_iff (z : ℍ) :
    z.imaginaryAxisProjection = z ↔ z.re = 0 := by
  refine ⟨fun h ↦ h ▸ z.re_imaginaryAxisProjection, fun hz ↦ ?_⟩
  refine ext_re_im (z.re_imaginaryAxisProjection.trans hz.symm) ?_
  rw [im_imaginaryAxisProjection]
  simpa only [coe_im, abs_of_pos z.im_pos] using (Complex.abs_im_eq_norm.mpr hz).symm

/-- The imaginary-axis projection is idempotent. -/
@[simp]
theorem imaginaryAxisProjection_imaginaryAxisProjection (z : ℍ) :
    z.imaginaryAxisProjection.imaginaryAxisProjection = z.imaginaryAxisProjection :=
  (imaginaryAxisProjection_eq_self_iff _).mpr z.re_imaginaryAxisProjection

/-- If `w.re = 0`, then
`Real.cosh (dist z w) = ‖(z : ℂ)‖ / z.im + (w.im - ‖(z : ℂ)‖) ^ 2 / (2 * z.im * w.im)`.
The square compares the heights of `w` and the projection, and the denominator uses the heights
of `z` and `w`. -/
theorem cosh_dist_of_re_eq_zero (z : ℍ) {w : ℍ} (hw : w.re = 0) :
    Real.cosh (dist z w) =
      ‖(z : ℂ)‖ / z.im + (w.im - ‖(z : ℂ)‖) ^ 2 / (2 * z.im * w.im) := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    simpa only [coe_re, coe_im] using (sub_eq_iff_eq_add.mp
      (Complex.sq_norm_sub_sq_im (z : ℂ))).symm
  rw [cosh_dist', hw, sub_zero, hnorm]
  field_simp [z.im_ne_zero, w.im_ne_zero]
  ring

/-- The hyperbolic cosine of the distance to the projection is the ratio of the projection height
to the original height. -/
theorem cosh_dist_imaginaryAxisProjection (z : ℍ) :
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

open Metric Real

/-- Hyperbolic distance to the vertical geodesic through the real endpoint `a`. -/
theorem infDist_vertical (z : ℍ) (a : ℝ) :
    infDist z {w : ℍ | w.re = a} = arsinh (|z.re - a| / z.im) := by
  let p := (-a) +ᵥ z
  have he : {w : ℍ | w.re = a} = (fun w : ℍ ↦ (-a) +ᵥ w) ⁻¹' {w : ℍ | w.re = 0} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, vadd_re]
    constructor <;> intro h <;> linarith
  rw [he, infDist_preimage (isometry_real_vadd (-a)) (AddAction.surjective (-a))]
  have hd : dist p p.imaginaryAxisProjection = arsinh (|z.re - a| / z.im) := by
    rw [dist_imaginaryAxisProjection, sub_eq_neg_add]
    simp only [p, vadd_re, vadd_im]
  rw [← hd]
  have hm : p.imaginaryAxisProjection ∈ {w : ℍ | w.re = 0} := p.re_imaginaryAxisProjection
  exact le_antisymm (infDist_le_dist_of_mem hm)
    ((le_infDist ⟨_, hm⟩).mpr fun _ hw ↦ p.dist_imaginaryAxisProjection_le hw)

private theorem dist_imaginaryAxisProjection_le_dist (z w : ℍ) :
    dist z.imaginaryAxisProjection w.imaginaryAxisProjection ≤ dist z w := by
  have hre : (z.imaginaryAxisProjection : ℂ).re = (w.imaginaryAxisProjection : ℂ).re := by
    simp only [coe_re, re_imaginaryAxisProjection]
  apply (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mp
  simp only [cosh_dist, Complex.dist_of_re_eq hre, coe_im, im_imaginaryAxisProjection]
  gcongr
  · simpa only [Complex.dist_eq] using dist_norm_norm_le (z : ℂ) (w : ℂ)
  · exact Complex.im_le_norm (z : ℂ)
  · exact Complex.im_le_norm (w : ℂ)

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- The nearest-point projection onto the imaginary axis is 1-Lipschitz. -/
theorem lipschitzWith_imaginaryAxisProjection :
    LipschitzWith 1 UpperHalfPlane.imaginaryAxisProjection :=
  LipschitzWith.mk_one UpperHalfPlane.dist_imaginaryAxisProjection_le_dist

/-- The arclength coordinate of the imaginary-axis projection is 1-Lipschitz. -/
theorem lipschitzWith_log_norm : LipschitzWith 1 (fun z : ℍ ↦ Real.log ‖(z : ℂ)‖) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  have haxis := UpperHalfPlane.dist_of_re_eq
    (z.re_imaginaryAxisProjection.trans w.re_imaginaryAxisProjection.symm)
  simpa only [haxis, UpperHalfPlane.im_imaginaryAxisProjection] using
    lipschitzWith_imaginaryAxisProjection.dist_le_mul z w

end TauCeti.UpperHalfPlane
