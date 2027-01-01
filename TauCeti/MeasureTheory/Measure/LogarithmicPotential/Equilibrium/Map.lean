/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Equilibrium.Basic
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Equilibrium measures of points and under similarities

A map that multiplies all distances by a constant `r ≠ 0` changes the logarithmic energy of every
measure by the same constant `-log r`, so it carries the equilibrium measures of a set `K` to those
of its image. In particular equilibrium measures may be computed in any space into which `K`
embeds isometrically.

A one-point set carries a single probability measure, the point mass, which is therefore its
equilibrium measure although its energy is infinite.

## Main results

* `MeasureTheory.ProbabilityMeasure.isEquilibriumMeasure_image_iff`: the equilibrium measures of
  `f '' K` are the images under `f` of the equilibrium measures of `K`.
* `MeasureTheory.ProbabilityMeasure.isEquilibriumMeasure_singleton_iff`: the equilibrium measure of
  a point is the point mass.
-/

public section

open Set
open scoped NNReal

namespace MeasureTheory.ProbabilityMeasure

variable {α β : Type*} [PseudoEMetricSpace α] [MeasurableSpace α] [PseudoEMetricSpace β]
  [MeasurableSpace β]

/-- Let `f` be a measurable embedding that multiplies all distances by `r ≠ 0`. The equilibrium
measures of `f '' K` are exactly the images under `f` of the equilibrium measures of `K`. -/
theorem isEquilibriumMeasure_image_iff {f : α → β} (hfm : MeasurableEmbedding f) {r : ℝ≥0}
    (hr : r ≠ 0) (hf : ∀ x y, edist (f x) (f y) = r * edist x y) {K : Set α}
    {ν : ProbabilityMeasure β} :
    IsEquilibriumMeasure (f '' K) ν ↔ ∃ μ, IsEquilibriumMeasure K μ ∧ μ.map f = ν := by
  have hcompl (μ : ProbabilityMeasure α) :
      (μ.map f : Measure β) (f '' K)ᶜ = 0 ↔ (μ : Measure α) Kᶜ = 0 := by
    rw [toMeasure_map, hfm.map_apply, preimage_compl, preimage_image_eq _ hfm.injective]
  -- Every probability measure carried by `f '' K` is an image under `f`.
  have hsurj (ν : ProbabilityMeasure β) (hν : (ν : Measure β) (f '' K)ᶜ = 0) :
      ∃ μ : ProbabilityMeasure α, μ.map f = ν := by
    have hrange : ∀ᵐ y ∂(ν : Measure β), y ∈ range f :=
      (measure_eq_zero_iff_ae_notMem.1 hν).mono fun _ hx =>
        image_subset_range f K (not_not.1 hx)
    have hmap := (hfm.measurePreserving_comap hrange).map_eq
    have : IsProbabilityMeasure (((ν : Measure β).comap f).map f) := hmap.symm ▸ inferInstance
    have hp := Measure.isProbabilityMeasure_of_map (μ := (ν : Measure β).comap f)
      hfm.measurable.aemeasurable
    exact ⟨⟨_, hp⟩, toMeasure_injective ((toMeasure_map _).trans hmap)⟩
  have henergy (μ₁ μ₂ : ProbabilityMeasure α) :
      (μ₁.map f).logarithmicEnergy ≤ (μ₂.map f).logarithmicEnergy ↔
        μ₁.logarithmicEnergy ≤ μ₂.logarithmicEnergy := by
    rw [μ₁.logarithmicEnergy_map_of_edist_eq hfm hr hf,
      μ₂.logarithmicEnergy_map_of_edist_eq hfm hr hf]
    refine ⟨fun h => ?_, fun h => EReal.sub_le_sub h le_rfl⟩
    simpa only [EReal.sub_add_cancel] using add_le_add_left h (Real.log r : EReal)
  constructor
  · intro h
    obtain ⟨hν, hmin⟩ := isEquilibriumMeasure_iff.1 h
    obtain ⟨μ, rfl⟩ := hsurj ν hν
    exact ⟨μ, isEquilibriumMeasure_iff.2 ⟨(hcompl μ).1 hν, fun μ' hμ' =>
      (henergy μ μ').1 (hmin _ ((hcompl μ').2 hμ'))⟩, rfl⟩
  · rintro ⟨μ, h, rfl⟩
    obtain ⟨hμ, hmin⟩ := isEquilibriumMeasure_iff.1 h
    refine isEquilibriumMeasure_iff.2 ⟨(hcompl μ).2 hμ, fun ν' hν' => ?_⟩
    obtain ⟨μ', rfl⟩ := hsurj ν' hν'
    exact (henergy μ μ').2 (hmin μ' ((hcompl μ').1 hν'))

/-- The equilibrium measure of a one-point set is the point mass, the only probability measure
carried by it. -/
@[simp]
theorem isEquilibriumMeasure_singleton_iff [MeasurableSingletonClass α] {x : α}
    {μ : ProbabilityMeasure α} :
    IsEquilibriumMeasure {x} μ ↔ (μ : Measure α) = Measure.dirac x := by
  have hdirac (ν : ProbabilityMeasure α) (hν : (ν : Measure α) {x}ᶜ = 0) :
      (ν : Measure α) = Measure.dirac x :=
    Measure.eq_dirac_of_measure_singleton_eq_one
      ((prob_compl_eq_zero_iff (measurableSet_singleton x)).1 hν)
  refine ⟨fun h => hdirac μ (isEquilibriumMeasure_iff.1 h).1, fun h =>
    isEquilibriumMeasure_iff.2 ⟨by simp [h], fun ν hν => ?_⟩⟩
  rw [toMeasure_injective (h.trans (hdirac ν hν).symm)]

end MeasureTheory.ProbabilityMeasure
