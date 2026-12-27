/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of the truncated norm

For an almost everywhere strongly measurable `f`, finiteness of the truncated integral
`∫ min (‖f‖, 1) dμ` is the same as integrability of the real function `min (‖f‖, 1)`. This
truncated integral is the integrability condition for integrals against a Poisson random measure.

## Main results

* `MeasureTheory.AEStronglyMeasurable.integrable_min_norm_one`: `min (‖f‖, 1)` is integrable when
  `∫ min (‖f‖, 1) dμ < ∞`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.AEStronglyMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If `∫ min (‖f‖, 1) dμ < ∞` for an almost everywhere strongly measurable `f`, then
`min (‖f‖, 1)` is integrable. -/
theorem integrable_min_norm_one {E : Type*} [SeminormedAddGroup E] {f : X → E}
    (hf : AEStronglyMeasurable f μ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) :
    Integrable (fun x ↦ min ‖f x‖ 1) μ := by
  refine ⟨(continuous_norm.min continuous_const).comp_aestronglyMeasurable hf, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  convert hfin using 3 with x
  rw [Real.eNorm_of_nonneg (le_min (norm_nonneg _) zero_le_one), ENNReal.ofReal_min,
    ofReal_norm, ENNReal.ofReal_one]

end MeasureTheory.AEStronglyMeasurable
