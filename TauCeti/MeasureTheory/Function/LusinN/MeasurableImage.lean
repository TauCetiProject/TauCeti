/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LusinN.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.Graph
public import TauCeti.MeasureTheory.MeasurableSpace.Projection
public import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable images and Lusin's property (N)

For an almost everywhere measurable map from a standard Borel space to a space with
measurable diagonal and an s-finite measure, property (N) ensures that the image of a
null-measurable domain is null-measurable. On a measurable subset of full relative measure
the map agrees with a measurable representative. Its image is the projection of a measurable
graph, so the measurable projection theorem applies. An open partial homeomorphism with property (N)
maps null-measurable subsets of its source to null-measurable sets, between any Borel spaces.

For real-valued maps with Lebesgue measure on the target, the converse only needs the
images of null subsets to be Lebesgue measurable. This gives a characterization of property
(N) for continuous maps.

## References

* E. Hewitt and K. Stromberg, *Real and Abstract Analysis*, Exercise (18.39)(b).
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {s : Set α}

/-- An almost everywhere measurable map with property (N) on a null-measurable set
has null-measurable image there if the source is standard Borel and the target has a
measurable diagonal and an s-finite measure. -/
theorem HasLusinN.nullMeasurableSet_image [StandardBorelSpace α] [MeasurableEq β]
    {ν : Measure β} [SFinite ν] {f : α → β} (hn : HasLusinN f s μ ν)
    (hs : NullMeasurableSet s μ) (hf : AEMeasurable f (μ.restrict s)) :
    NullMeasurableSet (f '' s) ν := by
  have he : s ∩ {x | f x = hf.mk f x} =ᵐ[μ] s :=
    Filter.inter_eventuallyEqSet_left.mpr hf.ae_mem_imp_eq_mk
  obtain ⟨u, hu, hm, hu'⟩ := (hs.congr he.symm).exists_measurable_subset_ae_eq
  refine NullMeasurableSet.congr ?_
    (hn.image_ae_eq_image_of_subset (hu.trans inter_subset_left) (hu'.trans he))
  rw [image_congr (g := hf.mk f) (fun x hx ↦ (hu hx).2), ← image_snd_graphOn]
  exact (hm.graphOn (hf.measurable_mk.comp measurable_subtypeVal)).nullMeasurableSet_image_snd

/-- The image of a null-measurable subset of the source of an open partial homeomorphism `e` is
null-measurable, when `e` has property (N) on its source. Unlike in
`TauCeti.HasLusinN.nullMeasurableSet_image`, neither space need be standard Borel. -/
theorem _root_.OpenPartialHomeomorph.nullMeasurableSet_image {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : OpenPartialHomeomorph X Y) (he : HasLusinN e e.source μ ν)
    {s : Set X} (hs : NullMeasurableSet s μ) (hse : s ⊆ e.source) :
    NullMeasurableSet (e '' s) ν := by
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  exact (e.measurableSet_image_of_subset_source ht (hts.trans hse)).nullMeasurableSet.congr
    ((he.mono hse).image_ae_eq_image_of_subset hts hst)

variable {f : α → ℝ}

/-- A real-valued map has property (N) for Lebesgue measure on the target if the image
of each null subset of `s` is Lebesgue measurable. No regularity of `f` is required. -/
theorem hasLusinN_of_nullMeasurableSet_image
    (h : ∀ t ⊆ s, μ t = 0 → NullMeasurableSet (f '' t)) : HasLusinN f s μ := by
  refine hasLusinN_def.mpr fun t ht h0 ↦ ?_
  by_contra hpos
  obtain ⟨u, hu, hnu⟩ := exists_subset_image_iff.mp (exists_subset_not_nullMeasurableSet hpos)
  exact hnu (h u (hu.trans ht) (measure_mono_null hu h0))

/-- A real-valued function continuous on a subset `s` of a standard Borel space with
measurable open sets maps all null-measurable subsets of `s` to Lebesgue measurable sets
exactly when it has property (N) there for Lebesgue measure on the target. -/
theorem _root_.ContinuousOn.nullMeasurableSet_image_iff_hasLusinN [TopologicalSpace α]
    [OpensMeasurableSpace α] [StandardBorelSpace α] (hf : ContinuousOn f s)
    (μ : Measure α := by volume_tac) :
    (∀ t ⊆ s, NullMeasurableSet t μ → NullMeasurableSet (f '' t)) ↔ HasLusinN f s μ :=
  ⟨fun h ↦ hasLusinN_of_nullMeasurableSet_image fun t ht h0 ↦ h t ht (.of_null h0),
    fun hn _ ht hm ↦ (hn.mono ht).nullMeasurableSet_image hm ((hf.mono ht).aemeasurable₀ hm)⟩

end TauCeti
