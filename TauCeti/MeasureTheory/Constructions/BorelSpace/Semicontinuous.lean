/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# Measurability of functions which are semicontinuous on a set

A function which is lower semicontinuous on a measurable set `s`, and arbitrary elsewhere, is
almost everywhere measurable for every measure carried by `s`. This is the version on a set of
Mathlib's `LowerSemicontinuous.measurable`, and the analogue of `ContinuousOn.aemeasurable`. It
applies to convex functions which are only controlled on a closed set of values.

## Main results

* `LowerSemicontinuousOn.aemeasurable`: a function which is lower semicontinuous on a measurable set
  `s` is almost everywhere measurable for the restrictions of measures to `s`.
* `LowerSemicontinuousOn.aemeasurable_map`: if moreover `g` is almost everywhere measurable with
  values in `s`, then `f` is almost everywhere measurable for the image measure by `g`.
* `LowerSemicontinuousOn.comp_aemeasurable`: in the same situation `f ∘ g` is almost everywhere
  measurable, even if `s` is not measurable.
-/

public section

open MeasureTheory Set

variable {α δ : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [LinearOrder α]
  [OrderTopology α] [SecondCountableTopology α] [TopologicalSpace δ] [MeasurableSpace δ]
  [OpensMeasurableSpace δ] {f : δ → α} {s : Set δ}

/-- A function which is lower semicontinuous on a measurable set `s` is almost everywhere measurable
with respect to `μ.restrict s`. -/
theorem LowerSemicontinuousOn.aemeasurable {μ : Measure δ} (hf : LowerSemicontinuousOn f s)
    (hs : MeasurableSet s) : AEMeasurable f (μ.restrict s) :=
  aemeasurable_restrict_of_measurable_subtype hs (lowerSemicontinuous_restrict_iff.2 hf).measurable

/-- If `f` is lower semicontinuous on a measurable set `s` and `g` is almost everywhere measurable
with values in `s`, then `f` is almost everywhere measurable with respect to `μ.map g`. -/
theorem LowerSemicontinuousOn.aemeasurable_map {Ω : Type*} {_ : MeasurableSpace Ω}
    {μ : Measure Ω} {g : Ω → δ} (hf : LowerSemicontinuousOn f s) (hs : MeasurableSet s)
    (hg : AEMeasurable g μ) (hgs : ∀ᵐ ω ∂μ, g ω ∈ s) : AEMeasurable f (μ.map g) := by
  rw [← Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hg hs).2 hgs)]
  exact hf.aemeasurable hs

/-- If `f` is lower semicontinuous on a set `s` and `g` is almost everywhere measurable with values
in `s`, then `f ∘ g` is almost everywhere measurable. The set `s` need not be measurable. -/
theorem LowerSemicontinuousOn.comp_aemeasurable {Ω : Type*} {_ : MeasurableSpace Ω}
    {μ : Measure Ω} {g : Ω → δ} (hf : LowerSemicontinuousOn f s) (hg : AEMeasurable g μ)
    (hgs : ∀ᵐ ω ∂μ, g ω ∈ s) : AEMeasurable (f ∘ g) μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · exact aemeasurable_zero_measure
  obtain ⟨g', hg', hgg'⟩ := hg.exists_measurable_subtype hgs (hgs.exists.imp' g fun _ h ↦ h)
  exact ((lowerSemicontinuous_restrict_iff.2 hf).measurable.comp hg').aemeasurable.congr
    (hgg'.fun_comp f).symm
