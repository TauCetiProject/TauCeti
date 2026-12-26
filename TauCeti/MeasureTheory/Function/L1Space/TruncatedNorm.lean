/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# The truncated norm `min (‖f‖, 1)`

For a function `f` on a measure space, the condition `∫ min (‖f‖, 1) dμ < ∞` is weaker than
integrability: it asks that `f` be integrable where `‖f‖ ≤ 1` and that `{‖f‖ > 1}` have finite
measure. It decides, for instance, the almost sure integrability of `f` against a Poisson random
measure with intensity `μ`.

## Main results

* `MeasureTheory.AEStronglyMeasurable.integrable_min_norm_one_iff`: for an almost everywhere
  strongly measurable `f`, the condition says that the real function `min (‖f‖, 1)` is integrable.
* `TauCeti.min_eNorm_smul_one_le`: `min (‖c • a‖, 1) ≤ (‖c‖ + 1) min (‖a‖, 1)`.
* `MeasureTheory.lintegral_min_eNorm_const_smul_lt_top`: the condition is preserved under scalar
  multiplication.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- For an almost everywhere strongly measurable `f`, the truncated norm `min (‖f‖, 1)` is
integrable if and only if its lower Lebesgue integral is finite. -/
theorem MeasureTheory.AEStronglyMeasurable.integrable_min_norm_one_iff {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [SeminormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    Integrable (fun x ↦ min ‖f x‖ 1) μ ↔ ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞ := by
  have hm : AEStronglyMeasurable (fun x ↦ min ‖f x‖ 1) μ := hf.norm.inf aestronglyMeasurable_const
  rw [Integrable, and_iff_right hm,
    hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ by positivity)]
  simp only [ENNReal.ofReal_min, ofReal_norm, ENNReal.ofReal_one]

section Smul

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [SeminormedAddGroup E] [SMulZeroClass 𝕜 E]
  [IsBoundedSMul 𝕜 E]

/-- Scaling by `c` increases the truncated norm `min (‖a‖, 1)` by a factor of at most
`‖c‖ + 1`. -/
theorem TauCeti.min_eNorm_smul_one_le (c : 𝕜) (a : E) :
    min ‖c • a‖ₑ 1 ≤ (‖c‖ₑ + 1) * min ‖a‖ₑ 1 := by
  rcases le_total ‖a‖ₑ 1 with ha | ha
  · rw [min_eq_left ha]
    exact (min_le_left _ _).trans (eNorm_smul_le.trans (by gcongr; exact le_self_add))
  · rw [min_eq_right ha, mul_one]
    exact (min_le_right _ _).trans le_add_self

/-- If `∫ min (‖f‖, 1) dμ` is finite, then so is `∫ min (‖c • f‖, 1) dμ`. -/
theorem MeasureTheory.lintegral_min_eNorm_const_smul_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → E} (hf : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) (c : 𝕜) :
    ∫⁻ x, min ‖c • f x‖ₑ 1 ∂μ < ∞ :=
  (lintegral_mono fun x ↦ TauCeti.min_eNorm_smul_one_le c (f x)).trans_lt
    ((lintegral_const_mul' (‖c‖ₑ + 1) _ (by finiteness)).trans_lt
      (ENNReal.mul_lt_top (by finiteness) hf))

end Smul
