/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Angle
public import TauCeti.Analysis.Contour.Curve.RoundedCorner
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Winding.RealIntegral.Argument
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.LinearAlgebra.Ray

/-!
# Turning of a rounded corner

For nonzero complex velocities that do not point in opposite directions, the smooth rounding
has signed turn `(w / v).arg` at every nonzero scale and, for positive half-width, unsigned
turn equal to the angle between the velocities. The curve model and its injectivity argument are in
`TauCeti.Analysis.Contour.Curve.RoundedCorner`.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped Real

namespace TauCeti

private theorem smoothRoundedCorner_velocity_div {v : ℂ} (hv : v ≠ 0) (w : ℂ)
    {δ : ℝ} (t : ℝ) :
    deriv (smoothRoundedCorner v w δ) t / v =
      1 + (Real.smoothTransition ((t + δ) / (2 * δ)) : ℂ) * (w / v - 1) := by
  rw [deriv_smoothRoundedCorner, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  ring

private theorem smoothRoundedCorner_velocity_div_mem_slitPlane {v w : ℂ}
    (hvw : ¬ SameRay ℝ v (-w)) {δ : ℝ} (t : ℝ) :
    deriv (smoothRoundedCorner v w δ) t / v ∈ Complex.slitPlane := by
  have hv := (ne_zero_and_ne_zero_of_not_sameRay hvw).1
  have hslit : w / v ∈ Complex.slitPlane :=
    div_mem_slitPlane_of_norm_sub_lt_add (by
      simpa only [← sub_eq_add_neg, norm_neg, norm_sub_rev v w, add_comm ‖v‖ ‖w‖] using
        not_sameRay_iff_norm_add_lt.mp hvw)
  rw [smoothRoundedCorner_velocity_div hv w]
  simpa only [Complex.real_smul] using
    Complex.starConvex_one_slitPlane.add_smul_sub_mem hslit
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- The angular velocity of the rounding is a nonnegative function of the parameter times the
constant `Im (conj v * w) / (2 * δ)`. -/
private theorem smoothRoundedCorner_angularVelocity_eq (v w : ℂ) {δ : ℝ} (t : ℝ) :
    (deriv (deriv (smoothRoundedCorner v w δ)) t / deriv (smoothRoundedCorner v w δ) t).im =
      deriv Real.smoothTransition ((t + δ) / (2 * δ)) /
          Complex.normSq (deriv (smoothRoundedCorner v w δ) t) *
        ((v.re * w.im - v.im * w.re) / (2 * δ)) := by
  have hθ := (((hasDerivAt_id t).add_const δ).div_const (2 * δ)).smoothTransition
  have hD : deriv (deriv (smoothRoundedCorner v w δ)) t =
      (deriv Real.smoothTransition ((t + δ) / (2 * δ)) * (1 / (2 * δ))) • (w - v) := by
    rw [funext (deriv_smoothRoundedCorner v w), smul_sub, sub_eq_neg_add, ← neg_smul]
    exact (((hθ.const_sub 1).smul_const v).add (hθ.smul_const w)).deriv
  rw [← inv_mul_eq_div, ← Contour.realWindingIntegrand_def, Contour.realWindingIntegrand_eq_div,
    hD, deriv_smoothRoundedCorner]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

private theorem smoothRoundedCorner_angularVelocity_sign (v w : ℂ) (δ : ℝ) :
    (∀ t, 0 ≤ (deriv (deriv (smoothRoundedCorner v w δ)) t /
      deriv (smoothRoundedCorner v w δ) t).im) ∨
    (∀ t, (deriv (deriv (smoothRoundedCorner v w δ)) t /
      deriv (smoothRoundedCorner v w δ) t).im ≤ 0) := by
  have hc (t : ℝ) : 0 ≤ deriv Real.smoothTransition ((t + δ) / (2 * δ)) /
      Complex.normSq (deriv (smoothRoundedCorner v w δ) t) :=
    div_nonneg (Real.smoothTransition.deriv_nonneg _) (Complex.normSq_nonneg _)
  simp only [smoothRoundedCorner_angularVelocity_eq]
  exact (le_total 0 ((v.re * w.im - v.im * w.re) / (2 * δ))).imp
    (fun h t ↦ mul_nonneg (hc t) h) fun h t ↦ mul_nonpos_of_nonneg_of_nonpos (hc t) h

/-- The signed angular velocity of a nonreversing corner integrates to its signed short turn,
at every nonzero scale. -/
theorem integral_im_deriv_deriv_smoothRoundedCorner_div_deriv_eq_arg_div
    {v w : ℂ} (hvw : ¬ SameRay ℝ v (-w))
    {δ : ℝ} (hδ : δ ≠ 0) :
    (∫ t in -δ..δ, (deriv (deriv (smoothRoundedCorner v w δ)) t /
      deriv (smoothRoundedCorner v w δ) t).im) = (w / v).arg := by
  have hv := (ne_zero_and_ne_zero_of_not_sameRay hvw).1
  have hc : ContDiff ℝ 1 (deriv (smoothRoundedCorner v w δ)) :=
    (contDiff_smoothRoundedCorner v w δ (n := 2)).deriv'
  have hi := hc.contDiffOn.absolutelyContinuousOnInterval
    |>.integral_realWindingIntegrand_eq_arg_mul_sub_arg_mul (a := -δ) (b := δ) (c := v⁻¹)
    fun t _ ↦ inv_mul_eq_div v _ ▸ smoothRoundedCorner_velocity_div_mem_slitPlane hvw t
  have hleft : deriv (smoothRoundedCorner v w δ) (-δ) = v := by simp
  have hright : deriv (smoothRoundedCorner v w δ) δ = w := by
    have he : (δ + δ) / (2 * δ) = 1 := by field_simp; ring
    simp [he]
  simpa only [Contour.realWindingIntegrand_def, inv_mul_eq_div, hleft, hright, div_self hv,
    Complex.arg_one, sub_zero] using hi

/-- The absolute angular velocity of a nonreversing corner integrates to its unsigned angle.
The rounding window has positive half-width. -/
theorem integral_abs_im_deriv_deriv_smoothRoundedCorner_div_deriv_eq_angle
    {v w : ℂ} (hvw : ¬ SameRay ℝ v (-w))
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in -δ..δ, |(deriv (deriv (smoothRoundedCorner v w δ)) t /
      deriv (smoothRoundedCorner v w δ) t).im|) = InnerProductGeometry.angle v w := by
  obtain ⟨hv, hw⟩ := ne_zero_and_ne_zero_of_not_sameRay hvw
  rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg (neg_ne_zero.mp hw) hv,
    ← integral_im_deriv_deriv_smoothRoundedCorner_div_deriv_eq_arg_div hvw hδ.ne']
  rcases smoothRoundedCorner_angularVelocity_sign v w δ with hp | hn
  · simp_rw [abs_of_nonneg (hp _)]
    exact (abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
      fun t _ ↦ hp t)).symm
  · have hi : (∫ t in -δ..δ, (deriv (deriv (smoothRoundedCorner v w δ)) t /
        deriv (smoothRoundedCorner v w δ) t).im) ≤ 0 := by
      have ha := intervalIntegral.integral_nonneg (μ := volume) (a := -δ) (b := δ) (by linarith)
        (fun t _ ↦ neg_nonneg.mpr (hn t))
      rwa [intervalIntegral.integral_neg, neg_nonneg] at ha
    simp_rw [abs_of_nonpos (hn _), intervalIntegral.integral_neg, abs_of_nonpos hi]

end TauCeti
