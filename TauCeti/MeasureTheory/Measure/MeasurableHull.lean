/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measurable hulls inside a measurable set

A subset `A` of a measurable set `Ω` lies in a measurable subset of `Ω` of the same measure:
intersect Mathlib's measurable hull `toMeasurable μ A` with `Ω`.

A measurable hull of `A` for a sum `μ + ν` of measures with `(μ + ν) A` finite is a measurable hull
for each summand.

For the trivial σ-algebra, the measurable hull of a nonempty set is the whole space, so every
nonempty set has full outer measure.

## Main results

* `MeasureTheory.exists_measurableSet_subset_measure_eq`: the measurable hull of `A` inside `Ω`.
* `MeasureTheory.Measure.measure_toMeasurable_add_left`,
  `MeasureTheory.Measure.measure_toMeasurable_add_right`: a measurable hull for `μ + ν` has the
  `μ`-measure and the `ν`-measure of the set.
* `MeasureTheory.measure_eq_measure_univ_of_eq_bot_of_nonempty`: for the trivial σ-algebra, a
  nonempty set has the measure of the whole space.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}

/-- For a map preserving the measure of images, one can compute overlap with the image of a
null-measurable set by pulling back the other set and using measurable hulls on both sides. -/
theorem measure_inter_image_eq_preimage_inter_toMeasurable {F : Type*} [MeasurableSpace F]
    {ν : Measure F} [SFinite ν] {f : E → F} (hf : ∀ s, ν (f '' s) = μ s)
    (K : Set F) (hΩ : NullMeasurableSet Ω μ)
    (hm : NullMeasurableSet (f '' toMeasurable μ Ω) ν) :
    ν (K ∩ f '' Ω) = μ (f ⁻¹' toMeasurable ν K ∩ toMeasurable μ Ω) := by
  have hh : ν (toMeasurable ν K ∩ f '' toMeasurable μ Ω) = ν (K ∩ f '' toMeasurable μ Ω) := by
    rw [inter_comm, ← Measure.restrict_apply₀ (hm.mono Measure.restrict_le_self),
      Measure.restrict_toMeasurable_of_sfinite,
      Measure.restrict_apply₀ (hm.mono Measure.restrict_le_self), inter_comm]
  rw [← image_preimage_inter, hf, ← measure_congr (.inter .rfl hΩ.toMeasurable_ae_eq),
    ← hf, image_preimage_inter, ← hh,
    ← image_preimage_inter, hf]

/-- For a jointly measurable family preserving image measures, overlap with a fixed set
is measurable in the parameter if the images of the measurable hull are null-measurable. -/
theorem _root_.Measurable.measure_inter_image {P F : Type*} [MeasurableSpace P] [MeasurableSpace F]
    [SFinite μ] {ν : Measure F} [SFinite ν] {f : P → E → F}
    (hf : Measurable fun q : P × E ↦ f q.1 q.2) (hvol : ∀ p s, ν (f p '' s) = μ s)
    (K : Set F) (hΩ : NullMeasurableSet Ω μ)
    (hm : ∀ p, NullMeasurableSet (f p '' toMeasurable μ Ω) ν) :
    Measurable fun p ↦ ν (K ∩ f p '' Ω) := by
  simp_rw [fun p ↦ measure_inter_image_eq_preimage_inter_toMeasurable (hvol p) K hΩ (hm p)]
  exact measurable_measure_prodMk_left
    ((hf (measurableSet_toMeasurable ν K)).inter (measurable_snd (measurableSet_toMeasurable μ Ω)))

/-- A subset `A` of a measurable set `Ω` lies in a measurable subset of `Ω` of the same measure. -/
theorem exists_measurableSet_subset_measure_eq {A : Set E} (hΩ : MeasurableSet Ω) (hA : A ⊆ Ω) :
    ∃ A', A ⊆ A' ∧ A' ⊆ Ω ∧ MeasurableSet A' ∧ μ A' = μ A :=
  ⟨toMeasurable μ A ∩ Ω, subset_inter (subset_toMeasurable μ A) hA, inter_subset_right,
    (measurableSet_toMeasurable μ A).inter hΩ,
    le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable A))
      (measure_mono (subset_inter (subset_toMeasurable μ A) hA))⟩

/-- For the trivial σ-algebra, every nonempty set has the measure of the whole space. -/
theorem measure_eq_measure_univ_of_eq_bot_of_nonempty {α : Type*} {m : MeasurableSpace α}
    (hm : m = ⊥) (μ : Measure α) {s : Set α} (hs : s.Nonempty) : μ s = μ univ := by
  have hmeas : MeasurableSet[⊥] (toMeasurable μ s) := hm ▸ measurableSet_toMeasurable μ s
  rw [← measure_toMeasurable s]
  rcases MeasurableSpace.measurableSet_bot_iff.mp hmeas with h | h
  · exact absurd h (hs.mono (subset_toMeasurable μ s)).ne_empty
  · rw [h]

namespace Measure

variable {ν : Measure E} {s : Set E}

/-- If `(μ + ν) s` is finite, the measurable hull of `s` for `μ + ν` has the same `μ`-measure as
`s`. -/
theorem measure_toMeasurable_add_left (hs : (μ + ν) s ≠ ∞) :
    μ (toMeasurable (μ + ν) s) = μ s := by
  simpa using measure_toMeasurable_add_inter_left MeasurableSet.univ hs

/-- If `(μ + ν) s` is finite, the measurable hull of `s` for `μ + ν` has the same `ν`-measure as
`s`. -/
theorem measure_toMeasurable_add_right (hs : (μ + ν) s ≠ ∞) :
    ν (toMeasurable (μ + ν) s) = ν s := by
  simpa using measure_toMeasurable_add_inter_right MeasurableSet.univ hs

end Measure

end MeasureTheory
