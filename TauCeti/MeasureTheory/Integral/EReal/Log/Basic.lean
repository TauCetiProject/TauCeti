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
import TauCeti.MeasureTheory.Integral.EReal.Linear

/-!
# Extended-real integrals of logarithms

The extended logarithm `ENNReal.log` of a function `X` with values in `[0, ∞]` has an extended-real
integral `MeasureTheory.erealIntegral`. Since `log x⁻¹ ≤ x⁻¹`, this integral is not `-∞` when `X⁻¹`
has finite integral. For a finite measure `P`, since `log z ≤ z - 1`, the integral of `log Y` is at
most the one of `log X` if `∫ Y / X dP` is at most the total mass of `P`. The tangent inequality of
the logarithm bounds from below the increase of the integral when a function `Y` is added to `X`.

On a nontrivial finite-dimensional real normed space with an additive Haar measure, the kernel
`z ↦ log ‖z - a‖`, written `z ↦ ENNReal.log ‖z - a‖ₑ` so that it takes the value `-∞` at its pole
`a`, has a finite extended-real integral `MeasureTheory.erealIntegral` over every compact set,
equal to the Bochner integral of `log ‖z - a‖`: the value `-∞` is taken only on the null set
`{a}`, and `log ‖z - a‖` is locally integrable (`TauCeti.locallyIntegrable_log_norm_sub_right`).

## Main declarations

* `MeasureTheory.erealIntegral_log_ne_bot`: the integral of `log X` is not `⊥` if `X⁻¹` has finite
  integral.
* `MeasureTheory.erealIntegral_log_le_erealIntegral_log`: comparison of the integrals of `log Y` and
  `log X` for a finite measure `P` such that `∫ Y / X dP ≤ P(α)`.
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
  rw [← ENNReal.log_inv]
  exact ENNReal.toENNReal_log_le _

/-- Let `P` be a finite measure and let `X` and `Y` be functions with values in `[0, ∞]`, almost
everywhere measurable for `P`. If `∫ Y / X dP` is at most the total mass of `P`, then the integral
of `log Y` is at most the one of `log X`. The integrals may be infinite. -/
theorem MeasureTheory.erealIntegral_log_le_erealIntegral_log {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → ℝ≥0∞} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (h : ∫⁻ x, Y x / X x ∂P ≤ P univ) :
    erealIntegral P (fun x ↦ ENNReal.log (Y x)) ≤ erealIntegral P (fun x ↦ ENNReal.log (X x)) := by
  set Z : α → ℝ≥0∞ := fun x ↦ Y x / X x
  have hZ : AEMeasurable Z P := hY.div hX
  have hZ_top : ∫⁻ x, Z x ∂P ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top P univ) h
  have hZ_int : Integrable (fun x ↦ (Z x).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hZ hZ_top
  have hg : erealIntegral P (fun x ↦ (((Z x).toReal - 1 : ℝ) : EReal)) =
      ((∫ x, ((Z x).toReal - 1) ∂P : ℝ) : EReal) :=
    erealIntegral_coe (hZ_int.sub' (integrable_const 1))
  have hg_le : ∫ x, ((Z x).toReal - 1) ∂P ≤ 0 := by
    rw [integral_sub hZ_int (integrable_const 1), integral_toReal hZ (ae_lt_top' hZ hZ_top)]
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top P univ) h
  -- `log Y ≤ log X + (Y / X - 1)`, also where `X` or `Y` is `0` or `∞`.
  have hlog : (fun x ↦ ENNReal.log (Y x)) ≤ᵐ[P]
      fun x ↦ ENNReal.log (X x) + (((Z x).toReal - 1 : ℝ) : EReal) := by
    filter_upwards [ae_lt_top' hZ hZ_top] with x hx
    rcases eq_or_ne (Y x) 0 with hY0 | hY0
    · simp [hY0]
    rcases eq_or_ne (X x) ∞ with hX_top | hX_top
    · rw [hX_top, ENNReal.log_top, EReal.top_add_coe]
      exact le_top
    have hX0 : X x ≠ 0 := fun h0 ↦ by simp [Z, h0, ENNReal.div_zero hY0] at hx
    have hZ0 : Z x ≠ 0 := (ENNReal.div_pos hY0 hX_top).ne'
    rw [← ENNReal.div_mul_cancel (b := Y x) hX0 hX_top, ENNReal.log_mul_add, add_comm,
      ENNReal.log_pos_real hZ0 hx.ne]
    gcongr
    exact Real.log_le_sub_one_of_pos (ENNReal.toReal_pos hZ0 hx.ne)
  calc erealIntegral P (fun x ↦ ENNReal.log (Y x))
    _ ≤ erealIntegral P (fun x ↦ ENNReal.log (X x)) +
        ((∫ x, ((Z x).toReal - 1) ∂P : ℝ) : EReal) := by
      rw [← hg, ← erealIntegral_add_of_ne_bot_of_ne_top (by fun_prop) (by fun_prop)
        (hg.trans_ne (EReal.coe_ne_bot _)) (hg.trans_ne (EReal.coe_ne_top _))]
      exact erealIntegral_mono_ae hlog
    _ ≤ erealIntegral P (fun x ↦ ENNReal.log (X x)) :=
      add_le_of_nonpos_right (EReal.coe_nonpos.2 hg_le)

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
