/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Support
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Topology.MetricSpace.GromovHausdorff

import TauCeti.Topology.MetricSpace.Isometry.Factor

/-!
# Measured isometries of the whole carrier

Two metric spaces with measures are *measured-isometric* when a measurable isometric bijection of
one whole carrier onto the other pushes the first measure to the second (Miermont, *Tessellations
of random maps of arbitrary genus*, 2009, §1.3; compare the rooted formulation of
Abraham–Delmas–Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance between (locally)
compact metric measure spaces*, 2013, Definition 2.2 in arXiv:1202.5464v1). Points outside
the support of the measure count: this is neither `TauCeti.MeasurePreservingIsometry`, which need
not be onto, nor an isometry of the supports as in the Gromov–Prokhorov theory.

`TauCeti.areMeasuredIsometric_iff` builds and takes apart the relation, and
`IsometryEquiv.areMeasuredIsometric_map` identifies a measure with its image under an isometric
bijection. On Borel spaces it is an
equivalence relation and carries supports (open sets of the source need only be measurable); it
always carries probability measures, measures of full support and diameters; and for nonempty
compact spaces it implies equality of Gromov–Hausdorff classes. On Borel spaces, point masses are
identified exactly when an isometric bijection of the carriers matches their atoms
(`TauCeti.areMeasuredIsometric_dirac_dirac_iff`; again, open sets of the source need only be
measurable). Measured isometry is also preserved, on Borel spaces, by a.e.-measurable surjections
that multiply all distances by one factor (`TauCeti.AreMeasuredIsometric.map_of_edist_eq_mul`), so
the class of the scaled space does not depend on the surjection that realizes the scaling. Maps with
dense range do not suffice: the inclusion of `ℚ` in `ℝ` keeps all distances.
-/

public section

open MeasureTheory Set
open scoped ENNReal

universe u v w

namespace TauCeti

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- `μ` on `X` and `ν` on `Y` are identified by a measure-preserving isometry of the whole
carriers: an isometric bijection `X ≃ᵢ Y` that is measurable and pushes `μ` to `ν`. Points
outside the supports count. -/
def AreMeasuredIsometric [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν

/-- The defining property of `AreMeasuredIsometric`: some isometric bijection of the whole
carriers is measurable and pushes `μ` to `ν`. Use it to build the relation or to take it
apart. -/
theorem areMeasuredIsometric_iff [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} :
    AreMeasuredIsometric μ ν ↔ ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν :=
  Iff.rfl

/-- Every space is measured-isometric to itself, by the identity. -/
@[simp]
theorem AreMeasuredIsometric.refl [MetricSpace X] [MeasurableSpace X] (μ : Measure X) :
    AreMeasuredIsometric μ μ :=
  ⟨IsometryEquiv.refl X, MeasurePreserving.id μ⟩

/-- An isometric bijection onto a Borel space identifies a measure with its image, when the open
sets of the source are measurable. -/
theorem _root_.IsometryEquiv.areMeasuredIsometric_map [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ᵢ Y)
    (μ : Measure X) : AreMeasuredIsometric μ (μ.map e) :=
  ⟨e, e.continuous.measurable.measurePreserving μ⟩

/-- Two point masses are identified exactly when an isometric bijection of the whole carriers sends
one atom to the other, when open sets of the source are measurable and the target is a Borel
space. -/
@[simp]
theorem areMeasuredIsometric_dirac_dirac_iff [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {x : X} {y : Y} :
    AreMeasuredIsometric (Measure.dirac x) (Measure.dirac y) ↔ ∃ e : X ≃ᵢ Y, e x = y := by
  rw [areMeasuredIsometric_iff]
  refine exists_congr fun e ↦ ?_
  have he : Measurable e := e.continuous.measurable
  rw [← dirac_eq_dirac_iff, ← Measure.map_dirac' he]
  exact ⟨MeasurePreserving.map_eq, fun h ↦ ⟨he, h⟩⟩

/-- For Borel spaces the relation is symmetric: the inverse isometry pushes `ν` back to `μ`. -/
theorem AreMeasuredIsometric.symm [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    (h : AreMeasuredIsometric μ ν) : AreMeasuredIsometric ν μ := by
  obtain ⟨e, he⟩ := h
  -- Mathlib's `MeasurePreserving.symm`, for the measurable equivalence underlying `e`
  exact ⟨e.symm, MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv he⟩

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

/-- If the first of two measured-isometric spaces carries a measure of full support, so does the
second. For the converse, `TauCeti.AreMeasuredIsometric.symm` needs Borel spaces. -/
theorem AreMeasuredIsometric.isOpenPosMeasure [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} (h : AreMeasuredIsometric μ ν)
    [μ.IsOpenPosMeasure] : ν.IsOpenPosMeasure := by
  obtain ⟨e, he⟩ := h
  exact ⟨fun U hU hne h0 ↦ (hU.preimage e.continuous).measure_ne_zero μ
    (hne.preimage e.surjective) (he.quasiMeasurePreserving.preimage_null h0)⟩

/-- **Scaling preserves measured isometry.** If `μ` and `ν` are measured-isometric and the
a.e.-measurable surjections `g : X → X'` and `h : Y → Y'` multiply all distances by the same factor
`a`, then the images of `μ` and `ν` are measured-isometric, when the open sets of `X'` are
measurable and `Y'` is a Borel space. For `μ = ν`, the images of `μ` under any two such surjections
are thus identified; for `a = 0` their carriers have at most one point. -/
theorem AreMeasuredIsometric.map_of_edist_eq_mul {X' Y' : Type*} [MetricSpace X]
    [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [MetricSpace X'] [MeasurableSpace X']
    [OpensMeasurableSpace X'] [MetricSpace Y'] [MeasurableSpace Y'] [BorelSpace Y']
    {μ : Measure X} {ν : Measure Y} (hμν : AreMeasuredIsometric μ ν) {a : ℝ≥0∞} {g : X → X'}
    {h : Y → Y'} (hg : Function.Surjective g) (hh : Function.Surjective h)
    (hgm : AEMeasurable g μ) (hhm : AEMeasurable h ν)
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hha : ∀ y y', edist (h y) (h y') = a * edist y y') :
    AreMeasuredIsometric (μ.map g) (ν.map h) := by
  obtain ⟨e, he⟩ := hμν
  obtain ⟨e', he'⟩ := hg.exists_isometryEquiv_comp_eq (hh.comp e.surjective) fun x x' ↦ by
    rw [hga, Function.comp_apply, Function.comp_apply, hha, e.edist_eq]
  have he'm : Measurable e' := e'.continuous.measurable
  exact ⟨e', he'm, by
    rw [AEMeasurable.map_map_of_aemeasurable he'm.aemeasurable hgm, he',
      ← AEMeasurable.map_map_of_aemeasurable (he.map_eq.symm ▸ hhm) he.aemeasurable, he.map_eq]⟩

/-- A measured isometry maps the support of the first measure onto the support of the second,
when open sets of the source are measurable and the target is a Borel space. -/
theorem AreMeasuredIsometric.exists_image_support [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X}
    {ν : Measure Y} (h : AreMeasuredIsometric μ ν) :
    ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν ∧ e '' μ.support = ν.support := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, he, ?_⟩
  rw [← he.map_eq]
  -- Tau Ceti's `support_map_homeomorph`, for the homeomorphism underlying `e`
  exact (Measure.support_map_homeomorph μ e.toHomeomorph).symm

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
