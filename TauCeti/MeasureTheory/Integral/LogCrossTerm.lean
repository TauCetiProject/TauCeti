/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.Multiplicative
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integration of logarithmic cross terms

The logarithmic denominator arising in a fractional linear composition of functions valued in
the unit disc is absolutely integrable whenever the two logarithmic defects are integrable.
The integral is controlled by the geometric mean of their logarithmic energies.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Filter

namespace MeasureTheory

private theorem memLp_sqrt_and_lpNorm_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) (h₀ : ∀ᵐ x ∂μ, 0 ≤ f x) :
    MemLp (fun x ↦ √(f x)) 2 μ ∧ lpNorm (fun x ↦ √(f x)) 2 μ = √(∫ x, f x ∂μ) := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hsq : (fun x ↦ (√(f x)) ^ 2) =ᵐ[μ] f :=
    h₀.mono fun _ hx ↦ Real.sq_sqrt hx
  refine ⟨(memLp_two_iff_integrable_sq hm).2 (hf.congr hsq.symm), ?_⟩
  rw [lpNorm_two_eq_sqrt_integral_norm_sq hm]
  congr 1
  apply integral_congr_ae
  filter_upwards [hsq] with x hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), hx]

/-- The absolute integral of the logarithmic cross term for two functions into the open unit
disc is at most the geometric mean of their integrable logarithmic defects. -/
theorem integrable_log_norm_one_add_mul_and_integral_abs_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a b : X → ℂ}
    (hma : AEMeasurable a μ) (hmb : AEMeasurable b μ)
    (ha : ∀ᵐ x ∂μ, ‖a x‖ < 1) (hb : ∀ᵐ x ∂μ, ‖b x‖ < 1)
    (hLa : Integrable (fun x ↦ -Real.log (1 - ‖a x‖ ^ 2)) μ)
    (hLb : Integrable (fun x ↦ -Real.log (1 - ‖b x‖ ^ 2)) μ) :
    Integrable (fun x ↦ Real.log ‖1 + a x * b x‖) μ ∧
      (∫ x, |Real.log ‖1 + a x * b x‖| ∂μ) ≤
        √(∫ x, -Real.log (1 - ‖a x‖ ^ 2) ∂μ) * √(∫ x, -Real.log (1 - ‖b x‖ ^ 2) ∂μ) := by
  have hnonneg {z : ℂ} (hz : ‖z‖ < 1) : 0 ≤ -Real.log (1 - ‖z‖ ^ 2) :=
    neg_nonneg.mpr (Real.log_nonpos (by nlinarith [norm_nonneg z]) (by nlinarith))
  obtain ⟨hMa, hNa⟩ := memLp_sqrt_and_lpNorm_eq hLa (ha.mono fun _ ↦ hnonneg)
  obtain ⟨hMb, hNb⟩ := memLp_sqrt_and_lpNorm_eq hLb (hb.mono fun _ ↦ hnonneg)
  have hdom := hMa.integrable_mul hMb
  have hbound := ha.and hb |>.mono fun x hx ↦
    Complex.abs_log_norm_one_add_mul_le_sqrt_mul_sqrt hx.1 hx.2
  have hm : AEMeasurable (fun x ↦ ‖1 + a x * b x‖) μ :=
    (aemeasurable_const.add (hma.mul hmb)).norm
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.log ‖1 + a x * b x‖) μ :=
    (Real.measurable_log.comp_aemeasurable hm).aestronglyMeasurable
  have hf := hdom.mono' hmeas (by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hbound)
  refine ⟨hf, (integral_mono_ae hf.abs hdom hbound).trans ?_⟩
  have h := hMa.integral_norm_mul_norm_le_lpNorm_mul_lpNorm hMb
  simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.mul_apply, hNa, hNb] using h

end MeasureTheory
