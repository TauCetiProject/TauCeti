/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Consequences of Markov's inequality

## Approximate upper bounds

Let `S` be a function with values in `ℝ≥0∞`, which need not be measurable. Suppose that, outside a
set `R` and an event of arbitrarily small measure, `S` is at most an almost everywhere measurable
function `h` whose integral is at most `B`, where `h` may depend on the event. Then
`μ {b ≤ S} ≤ μ R + B / b` (`TauCeti.meas_ge_le_add_div_of_forall_exists`). This is Markov's
inequality in the form suited to localization, where each stage of a localizing sequence gives a
bound outside a small event.

## σ-finiteness

By Markov's inequality, a measure for which countably many functions with values in `ℝ≥0∞` have
finite integrals, and are almost nowhere all zero, is σ-finite
(`MeasureTheory.sigmaFinite_of_ae_exists_ne_zero`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Markov's inequality from approximate upper bounds.** If, for every `δ > 0`, the function `S`
is at most an almost everywhere measurable function `h` of integral at most `B`, outside `R` and an
event of measure at most `δ`, then `μ {b ≤ S} ≤ μ R + B / b`. The function `h` may depend on `δ`,
and `S` need not be measurable. -/
theorem meas_ge_le_add_div_of_forall_exists {S : Ω → ℝ≥0∞} {R : Set Ω} {B b : ℝ≥0∞}
    (hb : b ≠ 0) (hb_top : b ≠ ∞)
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ h : Ω → ℝ≥0∞, AEMeasurable h μ ∧ ∫⁻ ω, h ω ∂μ ≤ B ∧
      μ (Rᶜ ∩ {ω | h ω < S ω}) ≤ δ) :
    μ {ω | b ≤ S ω} ≤ μ R + B / b := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  obtain ⟨h, hm, hB, hμ⟩ := h δ (by exact_mod_cast hδ)
  have hsub : {ω | b ≤ S ω} ⊆ R ∪ {ω | b ≤ h ω} ∪ (Rᶜ ∩ {ω | h ω < S ω}) := by
    intro ω hω
    by_cases hR : ω ∈ R
    · exact .inl (.inl hR)
    · rcases lt_or_ge (h ω) (S ω) with hS | hS
      · exact .inr ⟨hR, hS⟩
      · exact .inl (.inr (le_trans hω hS))
  calc μ {ω | b ≤ S ω}
    _ ≤ μ R + μ {ω | b ≤ h ω} + μ (Rᶜ ∩ {ω | h ω < S ω}) :=
        (measure_mono hsub).trans
          ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
    _ ≤ μ R + B / b + δ := by
        gcongr
        exact (meas_ge_le_lintegral_div hm hb hb_top).trans (ENNReal.div_le_div_right hB b)

end TauCeti

/-- **A criterion for σ-finiteness.** If countably many functions with values in `ℝ≥0∞` have finite
integrals and almost everywhere at least one of them is nonzero, then the measure is σ-finite. -/
theorem MeasureTheory.sigmaFinite_of_ae_exists_ne_zero {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [Countable ι] {f : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    (hfin : ∀ i, ∫⁻ x, f i x ∂μ ≠ ∞) (h : ∀ᵐ x ∂μ, ∃ i, f i x ≠ 0) : SigmaFinite μ := by
  have hμ : ∀ᵐ x ∂μ, x ∈ ⋃ i, {x | 0 < f i x} := by
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, pos_iff_ne_zero] using h
  have hi (i : ι) : SigmaFinite (μ.restrict {x | 0 < f i x}) :=
    TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top (hf i) zero_lt_one
      (by simpa using hfin i)
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite
