/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Measure.NullMeasurable

/-!
# Lower integrals and completion of a measure

Completing a measure enlarges the σ-algebra to the null-measurable sets, so more simple functions
compete in the supremum defining a lower Lebesgue integral. The integral is nevertheless unchanged,
for every function, measurable or not: a null-measurable function with values in `[0, ∞]` is almost
everywhere equal to a measurable one.

This turns statements about lower integrals of functions of a null-measurable map into statements
about a measurable map on the completed space.

Lower integrals also detect null-measurability: the lower integral of the indicator of a set is the
largest mass of a measurable subset, so if these numbers for a set and its complement exhaust a
finite measure, then the set is null-measurable.

## Main statements

* `MeasureTheory.lintegral_completion`: `∫⁻ x, f x ∂μ.completion = ∫⁻ x, f x ∂μ` for every `f`.
* `MeasureTheory.nullMeasurableSet_of_measure_univ_le_lintegral_indicator_add`: a set is
  null-measurable if the lower integrals of its indicator and of that of its complement add up to at
  least the total mass, which is finite.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Completing the measure does not change lower integrals. No measurability of `f` is needed. -/
@[simp]
theorem lintegral_completion (μ : Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ.completion = ∫⁻ x, f x ∂μ := by
  apply le_antisymm
  · obtain ⟨g, hg, hgf, hfg⟩ :=
      exists_measurable_le_lintegral_eq (α := NullMeasurableSpace α μ) (μ := μ.completion) f
    -- Measurability on the completed space `NullMeasurableSpace α μ` unfolds to `NullMeasurable`.
    have hg' : NullMeasurable (α := α) g μ := hg
    calc ∫⁻ x, f x ∂μ.completion = ∫⁻ x, g x ∂μ.completion := hfg
      _ = ∫⁻ x, g x ∂μ := MeasurePreserving.lintegral_comp' (α := NullMeasurableSpace α μ)
        μ.measurePreserving_id_completion hg'.aemeasurable
      _ ≤ ∫⁻ x, f x ∂μ := lintegral_mono hgf
  · obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq (μ := μ) f
    calc ∫⁻ x, f x ∂μ = ∫⁻ x, g x ∂μ := hfg
      _ = ∫⁻ x, g x ∂μ.completion := (MeasurePreserving.lintegral_comp
        (α := NullMeasurableSpace α μ) μ.measurePreserving_id_completion hg).symm
      _ ≤ ∫⁻ x, f x ∂μ.completion := lintegral_mono hgf

/-- **Lower integrals detect null-measurability.** If the lower integrals of the indicators of `A`
and of its complement add up to at least the total mass of a finite measure, then `A` is
null-measurable. -/
theorem nullMeasurableSet_of_measure_univ_le_lintegral_indicator_add [IsFiniteMeasure μ] {A : Set α}
    (h : μ univ ≤ ∫⁻ x, A.indicator 1 x ∂μ + ∫⁻ x, Aᶜ.indicator 1 x ∂μ) :
    NullMeasurableSet A μ := by
  obtain ⟨g, hg, hgA, hgi⟩ := exists_measurable_le_lintegral_eq μ (A.indicator (1 : α → ℝ≥0∞))
  obtain ⟨k, -, hkA, hki⟩ := exists_measurable_le_lintegral_eq μ (Aᶜ.indicator (1 : α → ℝ≥0∞))
  have hle (x : α) : g x + k x ≤ 1 := by
    have h1 := hgA x
    have h2 := hkA x
    by_cases hx : x ∈ A <;> simp_all
  have hae : (fun x ↦ g x + k x) =ᵐ[μ] fun _ ↦ 1 := by
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle) ?_ aemeasurable_const ?_
    · exact ((lintegral_mono hle).trans_lt (by simp)).ne
    · rw [lintegral_add_left hg, ← hgi, ← hki]
      simpa using h
  refine ⟨g ⁻¹' {1}, hg (measurableSet_singleton 1), ?_⟩
  filter_upwards [hae] with x hx
  have h1 := hgA x
  have h2 := hkA x
  by_cases hxA : x ∈ A
  · have hk0 : k x = 0 := by simpa [hxA] using h2
    simpa [hxA, hk0] using hx
  · have hg0 : g x = 0 := by simpa [hxA] using h1
    simp [hxA, hg0]

end MeasureTheory
