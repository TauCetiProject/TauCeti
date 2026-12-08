/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measured isometries of the whole carrier

Two metric spaces with measures are *measured-isometric* when an isometry of one whole carrier
onto the other pushes the first measure to the second (Miermont, *Tessellations of random maps
of arbitrary genus*, 2009, §1.3; Abraham–Delmas–Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov
distance between (locally) compact metric measure spaces*, 2013, Definition 2.2). Points outside
the support of the measure count: this is neither `TauCeti.MeasurePreservingIsometry`, which need
not be onto, nor an isometry of the supports as in the Gromov–Prokhorov theory.

The relation is an equivalence relation on Borel spaces (symmetry needs measurable open sets),
carries probability measures, supports and diameters, and for compact spaces implies equality of
Gromov–Hausdorff classes.
-/

public section

open MeasureTheory Set

universe u v w

namespace TauCeti

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- `μ` on `X` and `ν` on `Y` are identified by a measure-preserving isometry of the whole
carriers: an isometric bijection `X ≃ᵢ Y` pushing `μ` to `ν`. Points outside the supports
count. -/
def AreMeasuredIsometric [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν

/-- Every space is measured-isometric to itself, by the identity. -/
theorem AreMeasuredIsometric.refl [MetricSpace X] [MeasurableSpace X] (μ : Measure X) :
    AreMeasuredIsometric μ μ :=
  ⟨IsometryEquiv.refl X, MeasurePreserving.id μ⟩

/-- The inverse of a measure-preserving isometric bijection preserves the measures, when the
source σ-algebra is Borel and open sets of the target are measurable. -/
theorem measurePreserving_isometryEquiv_symm [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵢ Y) (he : MeasurePreserving e μ ν) : MeasurePreserving e.symm ν μ := by
  refine ⟨e.symm.continuous.measurable, ?_⟩
  rw [← he.map_eq, Measure.map_map e.symm.continuous.measurable he.measurable]
  simp only [Function.comp_def, IsometryEquiv.symm_apply_apply, Measure.map_id']

/-- The relation is symmetric, by the inverse isometry, when the first σ-algebra is Borel and
open sets of the second are measurable (in particular for Borel spaces). -/
theorem AreMeasuredIsometric.symm [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (h : AreMeasuredIsometric μ ν) : AreMeasuredIsometric ν μ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, measurePreserving_isometryEquiv_symm e he⟩

/-- The relation is transitive, by composing the isometries. -/
theorem AreMeasuredIsometric.trans [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [MetricSpace Z] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} (h : AreMeasuredIsometric μ ν) (h' : AreMeasuredIsometric ν ρ) :
    AreMeasuredIsometric μ ρ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', he'.comp he⟩

/-- Measured-isometric spaces carry probability measures together. -/
theorem AreMeasuredIsometric.isProbabilityMeasure [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (h : AreMeasuredIsometric μ ν) [IsProbabilityMeasure μ] : IsProbabilityMeasure ν := by
  obtain ⟨e, he⟩ := h
  rw [← he.map_eq]
  infer_instance

/-- A measure-preserving isometric bijection maps the support of the first measure onto the
support of the second, as soon as open sets of the target are measurable. -/
theorem isometryEquiv_image_support [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵢ Y) (he : MeasurePreserving e μ ν) : e '' μ.support = ν.support := by
  -- an open `V ⊆ X` has the measure of the open set `e '' V`
  have hopen : ∀ V : Set X, IsOpen V → μ V = ν (e '' V) := fun V hV ↦ by
    have hV' : IsOpen (e '' V) := e.toHomeomorph.isOpenMap V hV
    rw [← he.measure_preimage hV'.measurableSet.nullMeasurableSet, e.injective.preimage_image]
  ext y
  rw [← e.apply_symm_apply y, e.injective.mem_set_image, Measure.mem_support_iff_forall,
    Measure.mem_support_iff_forall]
  constructor
  · intro hx U hU
    obtain ⟨W, hWU, hWopen, hyW⟩ := mem_nhds_iff.mp hU
    have hV : IsOpen (e ⁻¹' W) := hWopen.preimage e.continuous
    calc 0 < μ (e ⁻¹' W) := hx _ (hV.mem_nhds (by simpa using hyW))
      _ = ν (e '' (e ⁻¹' W)) := hopen _ hV
      _ ≤ ν U := measure_mono ((image_preimage_subset e W).trans hWU)
  · intro hy U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    calc 0 < ν (e '' V) := hy _ ((e.toHomeomorph.isOpenMap V hVopen).mem_nhds
          (by simpa using mem_image_of_mem e hxV))
      _ = μ V := (hopen V hVopen).symm
      _ ≤ μ U := measure_mono hVU

/-- A measured isometry can be chosen to map support onto support (any measured isometry does),
as soon as open sets of the target are measurable. -/
theorem AreMeasuredIsometric.exists_image_support [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} (h : AreMeasuredIsometric μ ν) :
    ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν ∧ e '' μ.support = ν.support := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he, isometryEquiv_image_support e he⟩

/-- Measured-isometric spaces have the same extended diameter. -/
theorem AreMeasuredIsometric.ediam_univ [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} (h : AreMeasuredIsometric μ ν) :
    Metric.ediam (univ : Set X) = Metric.ediam (univ : Set Y) := by
  obtain ⟨e, -⟩ := h
  exact e.ediam_univ

/-- Measured-isometric spaces have the same diameter. -/
theorem AreMeasuredIsometric.diam_univ [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} (h : AreMeasuredIsometric μ ν) :
    Metric.diam (univ : Set X) = Metric.diam (univ : Set Y) := by
  obtain ⟨e, -⟩ := h
  exact e.diam_univ

/-- Measured-isometric nonempty compact spaces have the same class in Mathlib's
Gromov–Hausdorff space. -/
theorem AreMeasuredIsometric.toGHSpace_eq [MetricSpace X] [MeasurableSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [MeasurableSpace Y] [CompactSpace Y] [Nonempty Y]
    {μ : Measure X} {ν : Measure Y} (h : AreMeasuredIsometric μ ν) :
    GromovHausdorff.toGHSpace X = GromovHausdorff.toGHSpace Y := by
  obtain ⟨e, -⟩ := h
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩

end TauCeti
