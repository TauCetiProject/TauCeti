/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Euler's formula under the integral sign

For a real integrable `X` and a real measurable `Y`, the integral of `X exp (i Y)` splits into the
integrals of `X cos Y` and `X sin Y`.

## Main results

* `MeasureTheory.Integrable.integral_ofReal_mul_cexp_ofReal_mul_I`:
  `∫ X exp (i Y) = ∫ X cos Y + i ∫ X sin Y`.
-/

public section

namespace MeasureTheory

/-- **Euler's formula under the integral sign.** If `X` is integrable and `Y` is measurable, both
real-valued, then `∫ X exp (i Y) = ∫ X cos Y + (∫ X sin Y) i`. -/
theorem Integrable.integral_ofReal_mul_cexp_ofReal_mul_I {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {X Y : α → ℝ} (hX : Integrable X μ) (hY : AEMeasurable Y μ) :
    ∫ a, (X a : ℂ) * Complex.exp (Y a * Complex.I) ∂μ =
      ((∫ a, X a * Real.cos (Y a) ∂μ : ℝ) : ℂ) +
        ((∫ a, X a * Real.sin (Y a) ∂μ : ℝ) : ℂ) * Complex.I := by
  have hc : Integrable (fun a ↦ X a * Real.cos (Y a)) μ :=
    hX.mul_bdd (by fun_prop) (.of_forall fun a ↦ Real.abs_cos_le_one _)
  have hs : Integrable (fun a ↦ X a * Real.sin (Y a)) μ :=
    hX.mul_bdd (by fun_prop) (.of_forall fun a ↦ Real.abs_sin_le_one _)
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add hc.ofReal (hs.ofReal.mul_const _)]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only [Complex.exp_mul_I]
  push_cast
  ring

end MeasureTheory
