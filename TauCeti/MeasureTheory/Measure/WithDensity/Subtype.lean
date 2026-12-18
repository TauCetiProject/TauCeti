/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Densities on a subtype

An ambient density can be integrated on a measurable subset or used to weight the pullback
measure on the subtype. The two descriptions give the same masses. In particular an integral
of one gives a probability measure. If the ambient measure has full support and the subset
has dense interior, a positive density gives full support on the subtype.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- The mass of a measurable set in the subtype under an ambient density is the integral
of that density over the image of the set. -/
theorem withDensity_comap_apply (hs : MeasurableSet s) (f : α → ℝ≥0∞)
    {A : Set s} (hA : MeasurableSet A) :
    (μ.comap ((↑) : s → α)).withDensity (fun x ↦ f x) A = ∫⁻ x in (↑) '' A, f x ∂μ := by
  rw [withDensity_apply _ hA, setLIntegral_subtype hs A f]

/-- An ambient density of integral one on `s` induces a probability measure on the subtype. -/
theorem isProbabilityMeasure_withDensity_comap (hs : MeasurableSet s) {f : α → ℝ≥0∞}
    (hf : ∫⁻ x in s, f x ∂μ = 1) :
    IsProbabilityMeasure ((μ.comap ((↑) : s → α)).withDensity fun x ↦ f x) := by
  rwa [isProbabilityMeasure_iff, withDensity_comap_apply hs f .univ, Set.image_univ,
    Subtype.range_coe]

/-- On a measurable set with dense interior, a density that is almost everywhere positive
on the set preserves full support when pulling back the ambient measure to the subtype. -/
theorem isOpenPosMeasure_withDensity_comap [TopologicalSpace α] [μ.IsOpenPosMeasure]
    (hs : MeasurableSet s) (h : s ⊆ closure (interior s)) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict s)) (hpos : ∀ᵐ x ∂μ.restrict s, f x ≠ 0) :
    ((μ.comap ((↑) : s → α)).withDensity fun x ↦ f x).IsOpenPosMeasure := by
  have := Measure.isOpenPosMeasure_comap_subtype_of_subset_closure_interior (μ := μ) hs h
  exact (withDensity_absolutelyContinuous' ((aemeasurable_restrict_iff_comap_subtype hs).1 hf)
    ((ae_restrict_iff_subtype hs).1 hpos)).isOpenPosMeasure

end MeasureTheory
