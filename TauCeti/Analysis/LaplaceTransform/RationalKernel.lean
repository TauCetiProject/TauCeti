/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Exp.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Basic.Complex.Basic
import TauCeti.Basic.Complex.OfRealSub

/-!
# Laplace integrals of rational kernels

Integration by parts replaces the weight `t/(t² + 1)` by its integrable derivative
`(1 − t²)/(t² + 1)²`. This gives convergence even on the imaginary axis away from zero.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- The integrand left over when `∫ t e^{−zt}/(t² + 1) dt` is integrated by parts once. -/
theorem norm_exp_neg_mul_one_sub_sq_div_sq_add_one_sq_le {z : ℂ} (hz : 0 ≤ z.re)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)‖ ≤ (1 + t ^ 2)⁻¹ := by
  have hexp : ‖cexp (-(z * t))‖ ≤ 1 := by
    simpa only [neg_mul] using Complex.norm_exp_neg_mul_ofReal_le_one hz ht
  have hnum : ‖(1 : ℂ) - t ^ 2‖ ≤ 1 + t ^ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_one, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have hrat : ‖((1 : ℂ) - t ^ 2) / (t ^ 2 + 1) ^ 2‖ ≤ (1 + t ^ 2)⁻¹ :=
    calc ‖((1 : ℂ) - t ^ 2) / (t ^ 2 + 1) ^ 2‖
        = ‖(1 : ℂ) - t ^ 2‖ / (1 + t ^ 2) ^ 2 := by
          rw [norm_div, norm_pow, norm_ofReal_sq_add_one]
      _ ≤ (1 + t ^ 2) / (1 + t ^ 2) ^ 2 := by gcongr
      _ = (1 + t ^ 2)⁻¹ := by field_simp
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans hrat

/-- Continuity of the kernel obtained by integrating by parts. -/
theorem continuous_exp_neg_mul_one_sub_sq_div_sq_add_one_sq (z : ℂ) :
    Continuous fun t : ℝ ↦ cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2) :=
  Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
    fun t ↦ pow_ne_zero 2 ((add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)))

/-- Split the Laplace transform of `1/(t − i)` into the transforms of
`t/(t² + 1)` and `1/(t² + 1)` on the open right half-plane. -/
theorem integral_exp_neg_mul_smul_inv_sub_I_eq {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), cexp (-z * t) • ((t : ℂ) - I)⁻¹) =
      (∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / (t ^ 2 + 1)) +
      I * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1) := by
  rw [← integral_const_mul,
    ← integral_add (integrableOn_mul_exp_neg_mul_div_sq_add_one hz)
      ((integrableOn_exp_neg_mul_div_sq_add_one hz.le).const_mul I)]
  congr 1 with t
  have h1 := Complex.ofReal_sub_ne_zero_of_im_ne_zero (z := I) (by simp) t
  have h2 : (t : ℂ) ^ 2 + 1 ≠ 0 := (add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)
  rw [smul_eq_mul, neg_mul]
  field_simp
  linear_combination I_sq

/-- The derivative of `t/(t² + 1)` weighted by `exp(-zt)` is integrable on the positive
half-line even when `Re z = 0`. -/
theorem integrableOn_exp_neg_mul_one_sub_sq_div_sq_add_one_sq {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono'
    (continuous_exp_neg_mul_one_sub_sq_div_sq_add_one_sq z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      norm_exp_neg_mul_one_sub_sq_div_sq_add_one_sq_le hz (le_of_lt ht))

/-- One integration by parts:
`∫₀ᵀ t e^{−zt}/(t² + 1) dt → z⁻¹ ∫₀^∞ e^{−zt} (1 − t²)/(t² + 1)² dt` for `Re z ≥ 0`, `z ≠ 0`. -/
theorem tendsto_integral_mul_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1)) atTop
      (𝓝 (z⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))) := by
  have hint := integrableOn_exp_neg_mul_one_sub_sq_div_sq_add_one_sq hz
  have hparts (T : ℝ) (hT : 0 ≤ T) : ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1) =
      z⁻¹ * (∫ t in (0 : ℝ)..T, cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)) -
        z⁻¹ * (cexp (-(z * T)) / (T ^ 2 + 1) * T) := by
    let f : ℝ → ℂ := fun t ↦ t / ((t : ℂ) ^ 2 + 1)
    let g : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1) ^ 2
    have hg : Continuous g := by
      simpa [g] using continuous_exp_neg_mul_one_sub_sq_div_sq_add_one_sq 0
    have hd (t : ℝ) : HasDerivAt f (g t) t := by
      have h := ((hasDerivAt_id' (t : ℂ)).fun_div ((hasDerivAt_pow 2 (t : ℂ)).add_const 1)
        ((add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t))).comp_ofReal
      refine h.congr_deriv ?_
      dsimp [g]
      ring
    have h := intervalIntegral_cexp_neg_mul_smul_of_eq_add_intervalIntegral (f := f) z hT
      (hg.intervalIntegrable 0 T) fun t _ ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
          (hg.intervalIntegrable 0 t), add_sub_cancel]
    have hmul (t : ℝ) : cexp (-(z * t)) * f t = t * cexp (-(z * t)) / (t ^ 2 + 1) := by
      dsimp [f]
      rw [mul_comm, div_mul_eq_mul_div]
    simp only [smul_eq_mul, hmul, show f 0 = 0 by simp [f], sub_zero, neg_mul, g] at h
    rw [← mul_sub, eq_inv_mul_iff_mul_eq₀ hz0, div_mul_eq_mul_div, mul_comm (cexp _) (↑T : ℂ)]
    linear_combination -h
  have hbdry : Tendsto (fun T : ℝ ↦ cexp (-(z * T)) / (T ^ 2 + 1) * T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_mul, norm_real, Real.norm_of_nonneg hT.le]
    refine (mul_le_mul_of_nonneg_right
      (norm_exp_neg_mul_div_sq_add_one_le hz hT.le) hT.le).trans ?_
    rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hT]
    nlinarith
  have hlim := ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul z⁻¹).sub
    (hbdry.const_mul z⁻¹)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT using (hparts T hT).symm

end TauCeti
