/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic

/-!
# The extended-real integral of the logarithmic kernel

On a nontrivial finite-dimensional real normed space with an additive Haar measure, the kernel
`z ↦ log ‖z - a‖`, written `z ↦ ENNReal.log ‖z - a‖ₑ` so that it takes the value `-∞` at its pole
`a`, has a finite extended-real integral `MeasureTheory.erealIntegral` over every compact set,
equal to the Bochner integral of `log ‖z - a‖`: the value `-∞` is taken only on the null set
`{a}`, and `log ‖z - a‖` is locally integrable (`TauCeti.locallyIntegrable_log_norm_sub`).

## Main declarations

* `TauCeti.erealIntegral_restrict_log_enorm_sub`: the integral of the kernel over a compact set is
  the Bochner integral of `log ‖z - a‖`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **The extended-real integral of the logarithmic kernel over a compact set.** On a nontrivial
finite-dimensional space with an additive Haar measure, the extended-real integral of
`z ↦ log ‖z - a‖`, with the value `-∞` at `a`, over a compact set `K` equals the Bochner integral
`∫ z in K, log ‖z - a‖ ∂μ`. The proof uses that the value `-∞` is taken only on a null set and that
`log ‖z - a‖` is locally integrable (`TauCeti.locallyIntegrable_log_norm_sub`). -/
theorem erealIntegral_restrict_log_enorm_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (a : E) {K : Set E} (hK : IsCompact K) :
    erealIntegral (μ.restrict K) (fun z ↦ ENNReal.log ‖z - a‖ₑ) =
      ((∫ z in K, Real.log ‖z - a‖ ∂μ : ℝ) : EReal) := by
  have hae : (fun z ↦ ENNReal.log ‖z - a‖ₑ) =ᵐ[μ.restrict K]
      fun z ↦ ((Real.log ‖z - a‖ : ℝ) : EReal) :=
    ae_restrict_of_ae <| (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := μ) a)).mono
      fun z hz ↦ ENNReal.log_enorm_of_ne_zero (sub_ne_zero.2 (notMem_singleton_iff.1 hz))
  have hloc : LocallyIntegrable (fun z ↦ Real.log ‖z - a‖) μ := by
    simpa only [norm_sub_rev] using locallyIntegrable_log_norm_sub (μ := μ) a
  rw [erealIntegral_congr_ae hae, erealIntegral_coe (hloc.integrableOn_isCompact hK)]

end TauCeti
