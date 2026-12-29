/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import TauCeti.MeasureTheory.Measure.WithDensity.Trim.Basic

/-!
# Densities on a sub-σ-algebra and the Radon–Nikodym derivative

Let `m` be a sub-σ-algebra, and let `Y` be an `m`-measurable density on `m` of a finite measure `μ`
with respect to a measure `ν`, that is, `μ s = ∫⁻ ω in s, Y ω ∂ν` for every `m`-measurable set `s`.
If `μ ≪ ν` on the whole σ-algebra and `ν` is σ-finite on `m`, then `Y` is the conditional
expectation given `m` of the Radon–Nikodym derivative `μ.rnDeriv ν`.

## Main results

* `MeasureTheory.toReal_ae_eq_condExp_rnDeriv`: a density of `μ` with respect to `ν` on `m` is the
  conditional expectation of `μ.rnDeriv ν` given `m`, if `μ ≪ ν` and `ν` is σ-finite on `m`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}

/-- If `μ ≪ ν`, a density of `μ` with respect to `ν` on a sub-σ-algebra `m` on which `ν` is σ-finite
is the conditional expectation of the Radon–Nikodym derivative `μ.rnDeriv ν` given `m`. For the
Radon–Nikodym derivative of the trimmed measures this is Mathlib's
`MeasureTheory.toReal_rnDeriv_trim`. -/
theorem toReal_ae_eq_condExp_rnDeriv [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    [SigmaFinite (ν.trim hm)] {Y : Ω → ℝ≥0∞} (hYm : Measurable[m] Y)
    (hY : ∀ s, MeasurableSet[m] s → μ s = ∫⁻ ω in s, Y ω ∂ν) (hμν : μ ≪ ν) :
    (fun ω ↦ (Y ω).toReal) =ᵐ[ν] ν[fun ω ↦ (μ.rnDeriv ν ω).toReal | m] := by
  have h := toReal_rnDeriv_trim hm hμν
  rw [trim_eq_trim_withDensity_of_forall_setLIntegral_eq hm hY, trim_withDensity hm hYm] at h
  refine ae_eq_of_ae_eq_trim (hm := hm) (.trans ?_ h)
  exact (Measure.rnDeriv_withDensity (ν.trim hm) hYm).symm.fun_comp ENNReal.toReal

end MeasureTheory
