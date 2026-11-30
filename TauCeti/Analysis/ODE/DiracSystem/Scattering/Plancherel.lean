/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Logarithm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.ODE.DiracSystem.Scattering.HighFrequency
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The finite-time Dirac Plancherel identity

The high-frequency asymptotic of the scattering function and the Poisson recovery of its
logarithmic mass give Lebesgue integrability of the real-axis logarithmic modulus. The real-axis
scattering identity then gives the energy of the logarithmic reflection defect.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval ENNReal Topology

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ}

private theorem tendsto_mul_log_norm_diracScatteringA_mul_I
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    Tendsto (fun y : ℝ ↦ y * Real.log ‖diracScatteringA q t (y * I)‖) atTop
      (𝓝 ((1 / 2) * ∫ r in (0 : ℝ)..t, ‖q r‖ ^ 2)) := by
  have hfreq := tendsto_ofReal_mul_diracScatteringA_sub_one_mul_I hq ht
  have hinv : Tendsto (fun y : ℝ ↦ y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hzero : Tendsto (fun y : ℝ ↦ diracScatteringA q t (y * I) - 1) atTop (𝓝 0) := by
    refine ((continuous_ofReal.continuousAt.tendsto.comp hinv).mul hfreq).congr' ?_ |>.trans_eq ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [Function.comp_apply, ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hy.ne'),
        one_mul]
    · rw [ofReal_zero, zero_mul]
  have ha : Tendsto (fun y : ℝ ↦ diracScatteringA q t (y * I)) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hzero.add_const (1 : ℂ)
  have hd := Complex.hasDerivAt_log (z := 1) (by simp)
  have hs := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp ha
  rw [dslope_same, hd.deriv, inv_one] at hs
  have H := hfreq.mul hs
  have hlog (w : ℂ) : (w - 1) * dslope Complex.log 1 w = w.log := by
    simpa only [smul_eq_mul, log_one, sub_zero] using sub_smul_dslope Complex.log 1 w
  have h := continuous_re.continuousAt.tendsto.comp H
  simpa only [Function.comp_def, mul_one, ofReal_re, mul_assoc, hlog,
    mul_re, ofReal_im, zero_mul, sub_zero, log_re] using h

private theorem lintegral_ofReal_log_norm_diracScatteringA
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.log ‖diracScatteringA q t x‖) =
      ENNReal.ofReal (Real.pi / 2 * ∫ r in (0 : ℝ)..t, ‖q r‖ ^ 2) := by
  have hqI := hq.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  apply tendsto_nhds_unique (tendsto_ofReal_pi_mul_log_norm_diracScatteringA_mul_I hqI ht)
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_mul_log_norm_diracScatteringA_mul_I hq ht).const_mul Real.pi)
  convert h using 1 <;> simp [Function.comp_def, mul_assoc, div_eq_mul_inv]

/-- The real-axis logarithmic modulus of finite-time Dirac scattering is Lebesgue integrable. -/
theorem integrable_log_norm_diracScatteringA
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ Real.log ‖diracScatteringA q t x‖) := by
  have hqI := hq.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have ha (x : ℝ) : 1 ≤ ‖diracScatteringA q t x‖ :=
    one_le_norm_diracScatteringA hqI ht (by simp)
  have hc : Continuous (fun x : ℝ ↦ Real.log ‖diracScatteringA q t x‖) :=
    ((differentiable_diracScatteringA (uIcc_of_le ht ▸ hqI)).continuous.comp
      continuous_ofReal).norm.log (fun x ↦ (zero_lt_one.trans_le (ha x)).ne')
  refine ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
  simp only [Real.norm_of_nonneg (Real.log_nonneg (ha _))]
  rw [lintegral_ofReal_log_norm_diracScatteringA hq ht]
  exact ENNReal.ofReal_lt_top

/-- The finite-time Dirac Plancherel identity for the real-axis logarithmic modulus. -/
theorem integral_log_norm_diracScatteringA
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    ∫ x : ℝ, Real.log ‖diracScatteringA q t x‖ =
      Real.pi / 2 * ∫ r in (0 : ℝ)..t, ‖q r‖ ^ 2 := by
  have hqI := hq.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hnn : 0 ≤ᵐ[volume] (fun x : ℝ ↦ Real.log ‖diracScatteringA q t x‖) :=
    Eventually.of_forall fun x ↦ Real.log_nonneg (one_le_norm_diracScatteringA hqI ht (by simp))
  rw [integral_eq_lintegral_of_nonneg_ae hnn
      (integrable_log_norm_diracScatteringA hq ht).aestronglyMeasurable,
    lintegral_ofReal_log_norm_diracScatteringA hq ht, ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)

/-- The finite-time logarithmic reflection defect is Lebesgue integrable on the real axis. -/
theorem integrable_neg_log_one_sub_norm_diracScatteringB_div_A_sq
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ -Real.log (1 - ‖diracScatteringB q t x /
      diracScatteringA q t x‖ ^ 2)) := by
  have hqI := hq.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp_rw [log_one_sub_norm_diracScatteringB_div_A_sq hqI ht, neg_mul, neg_neg]
  exact (integrable_log_norm_diracScatteringA hq ht).const_mul 2

/-- The integral of the finite-time logarithmic reflection defect is π times the energy of the
truncated potential. -/
theorem integral_neg_log_one_sub_norm_diracScatteringB_div_A_sq
    (hq : MemLp q 2 (volume.restrict (Icc 0 t))) (ht : 0 ≤ t) :
    (∫ x : ℝ, -Real.log (1 - ‖diracScatteringB q t x / diracScatteringA q t x‖ ^ 2)) =
      Real.pi * ∫ r in (0 : ℝ)..t, ‖q r‖ ^ 2 := by
  have hqI := hq.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp_rw [log_one_sub_norm_diracScatteringB_div_A_sq hqI ht, neg_mul, neg_neg]
  rw [integral_const_mul, integral_log_norm_diracScatteringA hq ht]
  ring

end TauCeti
