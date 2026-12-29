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
import TauCeti.Data.EReal.Operations

/-!
# Extended-real integrals of logarithms

The extended logarithm `ENNReal.log` of a function `X` with values in `[0, ∞]` has an extended-real
integral `MeasureTheory.erealIntegral`. Since `log x⁻¹ ≤ x⁻¹`, this integral is not `-∞` when `X⁻¹`
has finite integral.

On a nontrivial finite-dimensional real normed space with an additive Haar measure, the kernel
`z ↦ log ‖z - a‖`, written `z ↦ ENNReal.log ‖z - a‖ₑ` so that it takes the value `-∞` at its pole
`a`, has a finite extended-real integral `MeasureTheory.erealIntegral` over every compact set,
equal to the Bochner integral of `log ‖z - a‖`: the value `-∞` is taken only on the null set
`{a}`, and `log ‖z - a‖` is locally integrable (`TauCeti.locallyIntegrable_log_norm_sub`).

## Main declarations

* `MeasureTheory.erealIntegral_log_ne_bot`: the integral of `log X` is not `⊥` if `X⁻¹` has finite
  integral.
* `TauCeti.erealIntegral_restrict_log_enorm_sub`: the integral of the kernel over a compact set is
  the Bochner integral of `log ‖z - a‖`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- The integral of the logarithm of a function `X` with values in `[0, ∞]` is not `-∞` if `X⁻¹` has
finite integral: the negative part of `log X` is at most `X⁻¹`. No measurability is needed. -/
theorem MeasureTheory.erealIntegral_log_ne_bot {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : α → ℝ≥0∞} (hX : ∫⁻ x, (X x)⁻¹ ∂μ ≠ ∞) :
    erealIntegral μ (fun x ↦ ENNReal.log (X x)) ≠ ⊥ := by
  refine erealIntegral_eq_bot_iff.not.2 (ne_top_of_le_ne_top hX (lintegral_mono fun x ↦ ?_))
  rw [← ENNReal.log_inv, EReal.toENNReal_le_iff]
  generalize (X x)⁻¹ = y
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  rcases eq_or_ne y ∞ with rfl | htop
  · simp
  rw [ENNReal.log_pos_real h0 htop, ← EReal.coe_ennreal_toReal htop, EReal.coe_le_coe_iff]
  exact Real.log_le_self ENNReal.toReal_nonneg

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
