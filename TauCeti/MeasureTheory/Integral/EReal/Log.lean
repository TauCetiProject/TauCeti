/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Concave
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.EReal.Linear

/-!
# Extended-real integrals of logarithms

The extended logarithm `ENNReal.log` of a function `X` with values in `[0, ∞]` has an extended-real
integral `MeasureTheory.erealIntegral`. Since `log x⁻¹ ≤ x⁻¹`, this integral is not `-∞` when `X⁻¹`
has finite integral. The tangent inequality of the logarithm bounds from below the increase of the
integral when a function `Y` is added to `X`.

On a nontrivial finite-dimensional real normed space with an additive Haar measure, the kernel
`z ↦ log ‖z - a‖`, written `z ↦ ENNReal.log ‖z - a‖ₑ` so that it takes the value `-∞` at its pole
`a`, has a finite extended-real integral `MeasureTheory.erealIntegral` over every compact set,
equal to the Bochner integral of `log ‖z - a‖`: the value `-∞` is taken only on the null set
`{a}`, and `log ‖z - a‖` is locally integrable (`TauCeti.locallyIntegrable_log_norm_sub_right`).

## Main declarations

* `MeasureTheory.erealIntegral_log_ne_bot`: the integral of `log X` is not `⊥` if `X⁻¹` has finite
  integral.
* `MeasureTheory.erealIntegral_log_add_lintegral_div_le`: the integral of `log (X + Y)` is at least
  the one of `log X` plus the integral of `Y / (X + Y)`.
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

/-- **The integrated tangent inequality of the logarithm.** For functions `X` and `Y` with values in
`[0, ∞]`, the integral of `log (X + Y)` is at least the integral of `log X` plus the integral of
`Y / (X + Y)`. The function `X` is almost everywhere measurable, `Y` is arbitrary, and no
integrability is assumed. -/
theorem MeasureTheory.erealIntegral_log_add_lintegral_div_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X : α → ℝ≥0∞} (hX : AEMeasurable X μ) (Y : α → ℝ≥0∞) :
    erealIntegral μ (fun x ↦ ENNReal.log (X x)) + (∫⁻ x, Y x / (X x + Y x) ∂μ : ℝ≥0∞) ≤
      erealIntegral μ fun x ↦ ENNReal.log (X x + Y x) := by
  by_cases hbot : erealIntegral μ (fun x ↦ ENNReal.log (X x)) = ⊥
  · simp [hbot]
  -- replace the ratio by a measurable minorant with the same integral
  obtain ⟨g, hg, hg_le, hg_eq⟩ := exists_measurable_le_lintegral_eq μ fun x ↦ Y x / (X x + Y x)
  rw [hg_eq, ← erealIntegral_coe_ennreal, ← erealIntegral_add_of_ne_bot
    (f := fun x ↦ ENNReal.log (X x)) (g := fun x ↦ (g x : EReal))
    (ENNReal.measurable_log.comp_aemeasurable hX) hg.coe_ereal_ennreal.aemeasurable hbot (by simp)]
  refine erealIntegral_mono fun x ↦ (add_le_add_right ?_ _).trans
    (ENNReal.log_add_div_add_le_log_add (X x) (Y x))
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (hg_le x)

namespace TauCeti

/-- **The extended-real integral of the logarithmic kernel over a compact set.** On a nontrivial
finite-dimensional space with an additive Haar measure, the extended-real integral of
`z ↦ log ‖z - a‖`, with the value `-∞` at `a`, over a compact set `K` equals the Bochner integral
`∫ z in K, log ‖z - a‖ ∂μ`. The proof uses that the value `-∞` is taken only on a null set and that
`log ‖z - a‖` is locally integrable (`TauCeti.locallyIntegrable_log_norm_sub_right`). -/
theorem erealIntegral_restrict_log_enorm_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (a : E) {K : Set E} (hK : IsCompact K) :
    erealIntegral (μ.restrict K) (fun z ↦ ENNReal.log ‖z - a‖ₑ) =
      ((∫ z in K, Real.log ‖z - a‖ ∂μ : ℝ) : EReal) := by
  have hae : (fun z ↦ ENNReal.log ‖z - a‖ₑ) =ᵐ[μ.restrict K]
      fun z ↦ ((Real.log ‖z - a‖ : ℝ) : EReal) :=
    ae_restrict_of_ae <| (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := μ) a)).mono
      fun z hz ↦ ENNReal.log_enorm_of_ne_zero (sub_ne_zero.2 (notMem_singleton_iff.1 hz))
  rw [erealIntegral_congr_ae hae,
    erealIntegral_coe ((locallyIntegrable_log_norm_sub_right a).integrableOn_isCompact hK)]

end TauCeti
