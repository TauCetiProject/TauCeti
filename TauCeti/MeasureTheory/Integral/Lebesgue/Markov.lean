/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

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
  refine Measure.sigmaFinite_of_countable (S := insert {x | ¬∃ i, f i x ≠ 0}
    (Set.range fun p : ι × ℕ ↦ {x | ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ f p.1 x}))
    ((Set.countable_range _).insert _) ?_ ?_
  · rintro _ (rfl | ⟨p, rfl⟩)
    · exact (ae_iff.1 h).trans_lt ENNReal.zero_lt_top
    · have h0 : ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
      exact (meas_ge_le_lintegral_div (hf p.1) h0 (ENNReal.inv_ne_top.2 (by simp))).trans_lt
        (ENNReal.div_lt_top (hfin p.1) h0)
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : ∃ i, f i x ≠ 0
    · obtain ⟨i, hi⟩ := hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hi
      refine ⟨_, Set.mem_insert_of_mem _ (Set.mem_range_self (i, n)), le_trans ?_ hn.le⟩
      exact ENNReal.inv_le_inv.2 (by exact_mod_cast n.le_succ)
    · exact ⟨_, Set.mem_insert _ _, hx⟩
