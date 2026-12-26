/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.MeasureTheory.Density.Topology.Basic

/-!
# Baire category in the density topology

Let `μ` be a locally finite measure on a second-countable metric space with the Besicovitch
covering property, such as Lebesgue measure on `ℝ`. In the density topology of `μ`, sets of first
category are null, and the density topology is a Baire space. If `μ` charges every nonempty open
set, then conversely every null set is nowhere dense, so that measure and category agree: nowhere
dense sets, meagre sets and null sets are the same, and a property holds on a residual set exactly
when it holds almost everywhere.

## Main results

* `TauCeti.baireSpace_densityTopology`: the density topology is a Baire space.
* `TauCeti.isNowhereDense_densityTopology_iff`, `TauCeti.isMeagre_densityTopology_iff`: the
  nowhere dense sets and the meagre sets of the density topology are the null sets, if `μ` charges
  every nonempty open set.
* `TauCeti.residual_densityTopology`: the residual filter of the density topology is the
  almost-everywhere filter of the measure, if `μ` charges every nonempty open set.

## Proof

A closed set of the density topology is null-measurable, so almost all of its points are density
points of it, and these are interior points. A closed set with empty interior is therefore null,
and so is every countable union of nowhere dense sets. Consequently a countable intersection of
dense open sets is conull, and it meets every nonempty open set `U` of positive measure. If instead
`U` is null, then every set has density zero at the points of `U`; these points are isolated and
belong to every dense set.

## References

* A. B. Kharazishvili, *Topics in Measure Theory and Real Analysis*, Atlantis Studies in
  Mathematics 2, Atlantis Press / World Scientific, 2009, Exercise 9, p. 408.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology

namespace TauCeti

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [SecondCountableTopology α]
  [BorelSpace α] [HasBesicovitchCovering α] {μ : Measure α} [IsLocallyFiniteMeasure μ]
  {s : Set α}

/-- A closed set of the density topology with empty interior is null. -/
theorem measure_eq_zero_of_interior_densityTopology_eq_empty
    (hs : IsClosed[densityTopology μ] s) (hint : @interior α (densityTopology μ) s = ∅) :
    μ s = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [nullMeasurableSet_iff_ae_le_essentialExterior_compl.1
    (nullMeasurableSet_of_isClosed_densityTopology hs)] with x hx hxs
  have : x ∈ @interior α (densityTopology μ) s := by
    rw [interior_densityTopology]
    exact ⟨hxs, isDensityPoint_iff_mem_essentialExterior.2 (hx hxs)⟩
  rwa [hint] at this

/-- A set nowhere dense in the density topology is null. -/
theorem measure_eq_zero_of_isNowhereDense_densityTopology
    (hs : @IsNowhereDense α (densityTopology μ) s) : μ s = 0 :=
  measure_mono_null (@subset_closure α (densityTopology μ) s)
    (measure_eq_zero_of_interior_densityTopology_eq_empty
      (@isClosed_closure α (densityTopology μ) s) hs)

/-- A set meagre in the density topology is null. -/
theorem measure_eq_zero_of_isMeagre_densityTopology
    (hs : @IsMeagre α (densityTopology μ) s) : μ s = 0 := by
  obtain ⟨S, hS, hSc, hsS⟩ :=
    (@isMeagre_iff_countable_union_isNowhereDense α (densityTopology μ) s).1 hs
  exact measure_mono_null hsS ((measure_sUnion_null_iff hSc).2 fun t ht =>
    measure_eq_zero_of_isNowhereDense_densityTopology (hS t ht))

/-- **The density topology is a Baire space.** -/
theorem baireSpace_densityTopology : @BaireSpace α (densityTopology μ) := by
  refine @BaireSpace.mk α (densityTopology μ) fun f hfo hfd => ?_
  rw [@dense_iff_inter_open α (densityTopology μ)]
  intro U hU hUne
  by_cases hμU : μ U = 0
  · -- Every set has density zero at a point `x` of a null density-open set `U`, so `x` is isolated.
    obtain ⟨x, hxU⟩ := hUne
    have huniv : HasDensityZeroAt univ x μ := by
      refine HasDensityZeroAt.mono
        (isDensityPoint_iff.1 ((isOpen_densityTopology_iff.1 hU).isDensityPoint hxU)) ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμU] with y hy _ using hy
    have hx : IsOpen[densityTopology μ] {x} := by
      rw [isOpen_densityTopology_iff, isDensityOpen_iff]
      rintro _ rfl
      exact isDensityPoint_iff.2 (huniv.mono (subset_univ _).eventuallySubset)
    refine ⟨x, hxU, mem_iInter.2 fun n => ?_⟩
    obtain ⟨y, hy, hyn⟩ := (@dense_iff_inter_open α (densityTopology μ) (f n)).1 (hfd n) {x} hx
      (singleton_nonempty x)
    exact mem_singleton_iff.1 hy ▸ hyn
  · -- The complements of the `f n` are null, so they do not cover `U`.
    have hnull : μ (⋂ n, f n)ᶜ = 0 := by
      rw [compl_iInter]
      refine measure_iUnion_null fun n => measure_eq_zero_of_interior_densityTopology_eq_empty
        ((@isClosed_compl_iff α (densityTopology μ) (f n)).2 (hfo n)) ?_
      rw [@interior_eq_empty_iff_dense_compl α (densityTopology μ), compl_compl]
      exact hfd n
    by_contra hempty
    refine hμU (measure_mono_null ?_ hnull)
    intro x hxU hx
    exact hempty ⟨x, hxU, hx⟩

section OpenPos

variable [μ.IsOpenPosMeasure]

/-- For a measure charging every open set, the sets nowhere dense in the density topology are
exactly the null sets. -/
@[simp]
theorem isNowhereDense_densityTopology_iff :
    @IsNowhereDense α (densityTopology μ) s ↔ μ s = 0 :=
  ⟨measure_eq_zero_of_isNowhereDense_densityTopology, fun hs =>
    @IsNowhereDense.of_isClosed_null α (densityTopology μ) _ s μ isOpenPosMeasure_densityTopology
      (isClosed_densityTopology_of_measure_eq_zero hs) hs⟩

/-- For a measure charging every open set, the sets meagre in the density topology are exactly the
null sets. -/
@[simp]
theorem isMeagre_densityTopology_iff : @IsMeagre α (densityTopology μ) s ↔ μ s = 0 :=
  ⟨measure_eq_zero_of_isMeagre_densityTopology, fun hs =>
    @IsNowhereDense.isMeagre α (densityTopology μ) s (isNowhereDense_densityTopology_iff.2 hs)⟩

/-- For a measure charging every open set, the residual sets of the density topology are exactly
the conull sets. -/
@[simp]
theorem residual_densityTopology : @residual α (densityTopology μ) = ae μ := by
  ext s
  rw [mem_ae_iff, ← isMeagre_densityTopology_iff, @IsMeagre.eq_def α (densityTopology μ),
    compl_compl]

end OpenPos

end TauCeti
