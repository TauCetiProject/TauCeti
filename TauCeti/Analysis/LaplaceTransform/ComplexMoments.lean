/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Taylor expansion of an exponential integral

An exponentially integrable weight gives a convergent expansion of the integral of
`exp (z * L x)` against that weight. Its coefficients are the complex moments of `L`
divided by factorials. The integration variable need not be real or carry a volume measure.
-/

public section

open MeasureTheory

namespace TauCeti

open scoped NNReal

/-- An exponential moment of order `r > 0` gives the Taylor expansion of the exponential
integral on the complex ball of radius `r`. -/
theorem hasFPowerSeriesOnBall_integral_cexp_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L f : α → ℂ} (hL : AEStronglyMeasurable L μ) {r : ℝ≥0} (hr : 0 < r)
    (hf : Integrable (fun x ↦ (Real.exp ((r : ℝ) * ‖L x‖) : ℂ) * f x) μ) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∫ x, Complex.exp (z * L x) * f x ∂μ)
      (.ofScalars ℂ fun n ↦ ∫ x, L x ^ n / n.factorial * f x ∂μ) 0 r := by
  let B (n : ℕ) (x : α) : ℝ := ((r : ℝ) * ‖L x‖) ^ n / n.factorial * ‖f x‖
  have hB (x : α) : HasSum (B · x) (Real.exp ((r : ℝ) * ‖L x‖) * ‖f x‖) := by
    simpa only [B, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * ‖L x‖)).mul_right ‖f x‖
  have hBint : Integrable (fun x ↦ ∑' n, B n x) μ := hf.norm.congr <| .of_forall fun x ↦ by
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      using (hB x).tsum_eq.symm
  have hfmeas : AEStronglyMeasurable f μ := by
    have hc : Continuous fun t : ℝ ↦ (Real.exp (-((r : ℝ) * t)) : ℂ) := by fun_prop
    have he := hc.comp_aestronglyMeasurable hL.norm
    exact (he.mul hf.aestronglyMeasurable).congr <| .of_forall fun x ↦ by
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
  have hs (z : ℂ) (hz : ‖z‖ ≤ r) :
      HasSum (fun n : ℕ ↦ (∫ x, L x ^ n / n.factorial * f x ∂μ) * z ^ n)
        (∫ x, Complex.exp (z * L x) * f x ∂μ) := by
    have heq (n : ℕ) (x : α) : (z * L x) ^ n / n.factorial * f x =
        (L x ^ n / n.factorial * f x) * z ^ n := by rw [mul_pow]; ring
    simp_rw [← integral_mul_const, ← heq]
    refine hasSum_integral_of_dominated_convergence B
      (fun n ↦ by
        simp only [div_eq_mul_inv]
        exact (((aestronglyMeasurable_const.mul hL).pow n).mul
          aestronglyMeasurable_const).mul hfmeas)
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ (hB x).summable) hBint
      (.of_forall fun x ↦ ?_)
    · simp only [B, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      gcongr
    · simpa only [← Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (z * L x)).mul_right (f x)
  refine ⟨?_, by exact_mod_cast hr, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_tendsto
    simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg] using
        (hs (r : ℝ) (by simp)).summable.norm.tendsto_atTop_zero
  · intro z hz
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hs z (le_of_lt (by simpa [edist_zero_right] using hz))

end TauCeti
