/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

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

variable {X R : Type*} [MeasurableSpace X] [SeminormedRing R] [NormOneClass R]
variable {μ : Measure X} {a b : X → R}

local notation "logDefect(" z ")" => (-Real.log (1 - ‖z‖ ^ 2))

omit [NormOneClass R] in
private theorem logDefect_nonneg {z : R} (hz : ‖z‖ < 1) : 0 ≤ logDefect(z) :=
  neg_nonneg.mpr (Real.log_nonpos (by nlinarith [norm_nonneg z]) (by nlinarith))

/-- The logarithmic cross term for functions of norm less than one is integrable when their
logarithmic defects are integrable. -/
theorem integrable_log_norm_one_add_mul [MeasurableSpace R] [OpensMeasurableSpace R]
    [MeasurableAdd R] [MeasurableMul₂ R] (hma : AEMeasurable a μ) (hmb : AEMeasurable b μ)
    (ha : ∀ᵐ x ∂μ, ‖a x‖ < 1) (hb : ∀ᵐ x ∂μ, ‖b x‖ < 1)
    (hLa : Integrable (fun x ↦ logDefect(a x)) μ)
    (hLb : Integrable (fun x ↦ logDefect(b x)) μ) :
    Integrable (fun x ↦ Real.log ‖1 + a x * b x‖) μ := by
  have hMa := hLa.memLp_two_sqrt (ha.mono fun _ ↦ logDefect_nonneg)
  have hMb := hLb.memLp_two_sqrt (hb.mono fun _ ↦ logDefect_nonneg)
  have hdom := hMa.integrable_mul hMb
  have hbound := ha.and hb |>.mono fun x hx ↦
    abs_log_norm_one_add_mul_le_sqrt_mul_sqrt hx.1 hx.2
  have hm : AEMeasurable (fun x ↦ ‖1 + a x * b x‖) μ :=
    continuous_norm.measurable.comp_aemeasurable
      ((measurable_const_add (1 : R)).comp_aemeasurable (hma.mul hmb))
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.log ‖1 + a x * b x‖) μ :=
    (Real.measurable_log.comp_aemeasurable hm).aestronglyMeasurable
  exact hdom.mono' hmeas (by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hbound)

/-- The integral of the absolute logarithmic cross term is at most the geometric mean of the
integrals of the two logarithmic defects. -/
theorem integral_abs_log_norm_one_add_mul_le [MeasurableSpace R] [OpensMeasurableSpace R]
    [MeasurableAdd R] [MeasurableMul₂ R] (hma : AEMeasurable a μ) (hmb : AEMeasurable b μ)
    (ha : ∀ᵐ x ∂μ, ‖a x‖ < 1) (hb : ∀ᵐ x ∂μ, ‖b x‖ < 1)
    (hLa : Integrable (fun x ↦ logDefect(a x)) μ)
    (hLb : Integrable (fun x ↦ logDefect(b x)) μ) :
    (∫ x, |Real.log ‖1 + a x * b x‖| ∂μ) ≤
      √(∫ x, logDefect(a x) ∂μ) * √(∫ x, logDefect(b x) ∂μ) := by
  have hnonnegA := ha.mono fun _ ↦ logDefect_nonneg
  have hnonnegB := hb.mono fun _ ↦ logDefect_nonneg
  have hMa := hLa.memLp_two_sqrt hnonnegA
  have hMb := hLb.memLp_two_sqrt hnonnegB
  have hNa := lpNorm_two_sqrt_eq_sqrt_integral hLa.aestronglyMeasurable hnonnegA
  have hNb := lpNorm_two_sqrt_eq_sqrt_integral hLb.aestronglyMeasurable hnonnegB
  have hdom := hMa.integrable_mul hMb
  have hbound := ha.and hb |>.mono fun x hx ↦
    abs_log_norm_one_add_mul_le_sqrt_mul_sqrt hx.1 hx.2
  have hi := integrable_log_norm_one_add_mul hma hmb ha hb hLa hLb
  refine (integral_mono_ae hi.abs hdom hbound).trans ?_
  have h := hMa.integral_norm_mul_norm_le_lpNorm_mul_lpNorm hMb
  simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.mul_apply, hNa, hNb] using h

end MeasureTheory
