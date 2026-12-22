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

For positive half-width and nonzero complex velocities that do not point in opposite
directions, the smooth rounding has signed turn `(w / v).arg` and unsigned turn equal
to the angle between the velocities. The curve model and its injectivity argument are in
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
  have hv := (ne_zero_and_ne_zero_of_not_sameRay_neg hvw).1
  have hslit : w / v ∈ Complex.slitPlane :=
    div_mem_slitPlane_of_norm_sub_lt_add (by
      simpa only [← sub_eq_add_neg, norm_neg, norm_sub_rev v w, add_comm ‖v‖ ‖w‖] using
        not_sameRay_iff_norm_add_lt.mp hvw)
  rw [smoothRoundedCorner_velocity_div hv w]
  simpa only [Complex.real_smul] using
    Complex.starConvex_one_slitPlane.add_smul_sub_mem hslit
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

private theorem hasDerivAt_smoothRoundedCornerTransition (δ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.smoothTransition ((s + δ) / (2 * δ)))
      (deriv Real.smoothTransition ((t + δ) / (2 * δ)) * (1 / (2 * δ))) t :=
  (((hasDerivAt_id t).add_const δ).div_const (2 * δ)).smoothTransition

private theorem smoothRoundedCorner_angularVelocity_eq {v : ℂ} (hv : v ≠ 0) (w : ℂ)
    {δ : ℝ} (t : ℝ) :
    (deriv (deriv (smoothRoundedCorner v w δ)) t / deriv (smoothRoundedCorner v w δ) t).im =
      (deriv (fun s : ℝ ↦ Real.smoothTransition ((s + δ) / (2 * δ))) t * (w / v).im) /
        Complex.normSq (deriv (smoothRoundedCorner v w δ) t / v) := by
  let θ (s : ℝ) := Real.smoothTransition ((s + δ) / (2 * δ))
  let z (s : ℝ) := deriv (smoothRoundedCorner v w δ) s / v
  have hθ : DifferentiableAt ℝ θ t :=
    (hasDerivAt_smoothRoundedCornerTransition δ t).differentiableAt
  have heq : z = fun s ↦ 1 + (θ s : ℂ) * (w / v - 1) :=
    funext (smoothRoundedCorner_velocity_div hv w)
  have hz' : HasDerivAt z (((deriv θ t : ℝ) : ℂ) * (w / v - 1)) t := by
    rw [heq]
    have hc := (Complex.ofRealCLM.hasFDerivAt (x := θ t)).comp_hasDerivAt t
      hθ.hasDerivAt
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply] using
      (hc.mul_const (w / v - 1)).const_add 1
  have hratio : deriv (deriv (smoothRoundedCorner v w δ)) t /
      deriv (smoothRoundedCorner v w δ) t = deriv z t / z t := by
    simp only [z, deriv_div_const, div_div_div_cancel_right₀ hv]
  rw [hratio, ← inv_mul_eq_div, ← Contour.realWindingIntegrand_def,
    Contour.realWindingIntegrand_eq_div, hz'.deriv, heq,
    smoothRoundedCorner_velocity_div hv w]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im,
    Complex.one_im, Complex.mul_im, Complex.sub_im, zero_add, add_zero]
  congr 1
  ring

private theorem smoothRoundedCorner_angularVelocity_sign {v w : ℂ}
    (hvw : ¬ SameRay ℝ v (-w)) {δ : ℝ} (hδ : 0 < δ) :
    (∀ t, 0 ≤ (deriv (deriv (smoothRoundedCorner v w δ)) t /
      deriv (smoothRoundedCorner v w δ) t).im) ∨
    (∀ t, (deriv (deriv (smoothRoundedCorner v w δ)) t /
      deriv (smoothRoundedCorner v w δ) t).im ≤ 0) := by
  have hv := (ne_zero_and_ne_zero_of_not_sameRay_neg hvw).1
  have hθ (t : ℝ) : 0 ≤ deriv (fun s : ℝ ↦ Real.smoothTransition ((s + δ) / (2 * δ))) t := by
    rw [(hasDerivAt_smoothRoundedCornerTransition δ t).deriv]
    exact mul_nonneg (Real.smoothTransition.deriv_nonneg _) (by positivity)
  rcases le_total 0 (w / v).im with hp | hn
  · exact Or.inl fun t ↦ by
      rw [smoothRoundedCorner_angularVelocity_eq hv w]
      exact div_nonneg (mul_nonneg (hθ t) hp) (Complex.normSq_nonneg _)
  · exact Or.inr fun t ↦ by
      rw [smoothRoundedCorner_angularVelocity_eq hv w]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hθ t) hn)
        (Complex.normSq_nonneg _)

/-- The signed angular velocity of a nonreversing corner integrates to its signed short turn.
The rounding window has positive half-width. -/
theorem integral_im_deriv_deriv_smoothRoundedCorner_div_deriv_eq_arg_div
    {v w : ℂ} (hvw : ¬ SameRay ℝ v (-w))
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in -δ..δ, (deriv (deriv (smoothRoundedCorner v w δ)) t /
      deriv (smoothRoundedCorner v w δ) t).im) = (w / v).arg := by
  have hv := (ne_zero_and_ne_zero_of_not_sameRay_neg hvw).1
  let z (t : ℝ) := deriv (smoothRoundedCorner v w δ) t / v
  have hc : ContDiff ℝ 1 (deriv (smoothRoundedCorner v w δ)) :=
    (contDiff_smoothRoundedCorner v w δ (n := 2)).deriv'
  have hz : ContDiff ℝ 1 z := hc.div_const v
  have hi := hz.contDiffOn.absolutelyContinuousOnInterval
    |>.integral_realWindingIntegrand_eq_arg_sub_arg (a := -δ) (b := δ)
    (fun t _ ↦ smoothRoundedCorner_velocity_div_mem_slitPlane hvw t)
  have hratio (t : ℝ) : Contour.realWindingIntegrand (z t) (deriv z t) =
      (deriv (deriv (smoothRoundedCorner v w δ)) t / deriv (smoothRoundedCorner v w δ) t).im := by
    rw [Contour.realWindingIntegrand_def, inv_mul_eq_div]
    simp only [z, deriv_div_const, div_div_div_cancel_right₀ hv]
  have hleft : z (-δ) = 1 := by
    simp [z, hv]
  have hright : z δ = w / v := by
    have he : (δ + δ) / (2 * δ) = 1 := by field_simp; ring
    simp [z, he]
  simpa only [hratio, hleft, hright, Complex.arg_one, sub_zero] using hi

/-- The absolute angular velocity of a nonreversing corner integrates to its unsigned angle.
The rounding window has positive half-width. -/
theorem integral_abs_im_deriv_deriv_smoothRoundedCorner_div_deriv_eq_angle
    {v w : ℂ} (hvw : ¬ SameRay ℝ v (-w))
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in -δ..δ, |(deriv (deriv (smoothRoundedCorner v w δ)) t /
      deriv (smoothRoundedCorner v w δ) t).im|) = InnerProductGeometry.angle v w := by
  obtain ⟨hv, hw⟩ := ne_zero_and_ne_zero_of_not_sameRay_neg hvw
  rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hw hv,
    ← integral_im_deriv_deriv_smoothRoundedCorner_div_deriv_eq_arg_div hvw hδ]
  rcases smoothRoundedCorner_angularVelocity_sign hvw hδ with hp | hn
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
