/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measure-preserving maps onto their image

A map `f` that preserves the measure of the images of all measurable subsets of a measurable set
`A` is measure preserving from the measure restricted to `A` to the measure restricted to `f '' A`
(`Measurable.measurePreserving_restrict_image`); the image need not be measurable. Conversely, a
map on a standard Borel space that is measure preserving from `μ` restricted to `U` to `ν`
restricted to `V`, and injective on `U`, preserves the measure of the images of the measurable
subsets of `U` that it maps into `V` (`MeasureTheory.MeasurePreserving.measure_image_of_injOn`).
Mathlib's `MeasureTheory.MeasurePreserving.restrict_image_emb` is the case of a measurable
embedding of the whole space.
-/

public section

open Set

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → β}

/-- A measurable map that preserves the measure of the images of the measurable subsets of a
measurable set `A` is measure preserving from `μ` restricted to `A` to `ν` restricted to
`f '' A`. -/
theorem _root_.Measurable.measurePreserving_restrict_image (hf : Measurable f) {A : Set α}
    (hA : MeasurableSet A) (h : ∀ B ⊆ A, MeasurableSet B → ν (f '' B) = μ B) :
    MeasurePreserving f (μ.restrict A) (ν.restrict (f '' A)) := by
  refine ⟨hf, Measure.ext fun T hT ↦ ?_⟩
  rw [Measure.map_apply hf hT, Measure.restrict_apply (hf hT), Measure.restrict_apply hT,
    ← h _ inter_subset_right ((hf hT).inter hA), inter_comm (f ⁻¹' T) A,
    image_inter_preimage, inter_comm (f '' A) T]

/-- A map that is measure preserving from `μ` restricted to `U` to `ν` restricted to `V`, and
injective on `U`, preserves the measure of the image of every measurable subset of `U` that it maps
into `V`. -/
theorem MeasurePreserving.measure_image_of_injOn [StandardBorelSpace α]
    [MeasurableSpace.CountablySeparated β] {U A : Set α} {V : Set β}
    (hf : MeasurePreserving f (μ.restrict U) (ν.restrict V)) (hinj : InjOn f U) (hAU : A ⊆ U)
    (hA : MeasurableSet A) (hAV : MapsTo f A V) : ν (f '' A) = μ A := by
  have hfA : MeasurableSet (f '' A) := hA.image_of_measurable_injOn hf.measurable (hinj.mono hAU)
  have hpre := hf.measure_preimage hfA.nullMeasurableSet
  rwa [Measure.restrict_apply hfA, inter_eq_left.2 hAV.image_subset,
    Measure.restrict_apply (hf.measurable hfA), hinj.preimage_image_inter hAU, eq_comm] at hpre

end MeasureTheory
