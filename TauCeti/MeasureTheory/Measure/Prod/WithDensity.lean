/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sections and marginals of a weighted product measure

For a joint density `f` with respect to `μ.prod ν`, the density of the first marginal is
obtained by integrating out the second variable. This is the normalizer needed to turn
sections of `f` into conditional densities. Only the second reference measure must be s-finite.
The integral over a vertical section of a measurable set is the integral of the extension by zero
off the set (`MeasureTheory.setLIntegral_preimage_prodMk_eq_lintegral_indicator`).
-/

public section

open scoped ENNReal

/-- The integral of `f (x, ·)` over the vertical section at `x` of a measurable set `s` is the
integral of `f (x, ·)` extended by zero off `s`. -/
theorem MeasureTheory.setLIntegral_preimage_prodMk_eq_lintegral_indicator {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν : MeasureTheory.Measure β} {s : Set (α × β)}
    (hs : MeasurableSet s) (f : α × β → ℝ≥0∞) (x : α) :
    ∫⁻ y in Prod.mk x ⁻¹' s, f (x, y) ∂ν = ∫⁻ y, s.indicator f (x, y) ∂ν := by
  rw [← MeasureTheory.lintegral_indicator (measurable_prodMk_left hs)]
  exact MeasureTheory.lintegral_congr fun y ↦ Set.indicator_comp_right (Prod.mk x) (x := y)

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α × β → ℝ≥0∞}

/-- The mass assigned to a measurable set by a joint density is the integral of the
masses of its vertical sections. -/
theorem withDensity_prod_apply (hf : AEMeasurable f (μ.prod ν)) {s : Set (α × β)}
    (hs : MeasurableSet s) :
    (μ.prod ν).withDensity f s = ∫⁻ x, ∫⁻ y in Prod.mk x ⁻¹' s, f (x, y) ∂ν ∂μ := by
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_prod _ (hf.indicator hs)]
  exact lintegral_congr fun x ↦ (setLIntegral_preimage_prodMk_eq_lintegral_indicator hs f x).symm

/-- Integrating a joint density in the second variable gives a density for the first
marginal, without a finiteness assumption on the joint law. -/
theorem fst_withDensity_prod (hf : AEMeasurable f (μ.prod ν)) :
    ((μ.prod ν).withDensity f).fst = μ.withDensity fun x ↦ ∫⁻ y, f (x, y) ∂ν := by
  ext s hs
  rw [fst_apply hs, withDensity_prod_apply hf (measurable_fst hs), withDensity_apply _ hs,
    ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [Set.preimage, hx]

end MeasureTheory.Measure
