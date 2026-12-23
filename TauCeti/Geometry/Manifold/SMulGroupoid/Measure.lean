/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.Geometry.Manifold.SMulGroupoid.Basic
public import TauCeti.MeasureTheory.Measure.Glue
public import TauCeti.MeasureTheory.Measure.OpenPartialHomeomorph

/-!
# The measure of a (G, X)-manifold

Let a group `G` act on a space `X` by homeomorphisms that preserve a measure `μ`, and let `M` be a
(G, X)-manifold: a space whose transition maps between charts are given near each point by elements
of `G`. Measuring a subset of the source of a chart by the `μ`-measure of its image does not depend
on the chart, so the measures of the charts glue to a measure on `M`. For translations of a vector
space and Lebesgue measure this is the flat volume of a translation manifold.

## Main definitions

* `TauCeti.smulGroupoidMeasure G μ M`: the measure on `M` that every chart carries to `μ`.

## Main results

* `TauCeti.map_restrict_smulGroupoidMeasure`: every chart of the maximal atlas carries the measure,
  restricted to the source, to `μ`, restricted to the target.
* `TauCeti.eq_smulGroupoidMeasure`: this property for the preferred charts determines the measure.
* `TauCeti.smulGroupoidMeasure_image_eq`: the measure through a parametrisation by a subset of `X`.
* `TauCeti.measurePreserving_smulGroupoidMeasure`: homeomorphisms that are given by elements of `G`
  in charts preserve the measures.

The measure is positive on nonempty open sets, locally finite, or without atoms, if `μ` is.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Manifold Pointwise

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

section Overlap

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

/-- If near a point of both sources two charts differ by an element of `G`, and `G` preserves `μ`,
then the measures pulled back from `μ` through the two charts agree near the point. -/
theorem exists_nhds_comapMeasure_restrict_eq [SMulInvariantMeasure G X μ]
    {e e' : OpenPartialHomeomorph M X} {y : M} (hy : y ∈ e.source) (hy' : y ∈ e'.source)
    (h : ∃ g : G, e' =ᶠ[𝓝 y] fun z ↦ g • e z) :
    ∃ u ∈ 𝓝 y, (e.comapMeasure μ).restrict u = (e'.comapMeasure μ).restrict u := by
  obtain ⟨g, hg⟩ := h
  have hs : ∀ᶠ z in 𝓝 y, z ∈ e.source ∧ z ∈ e'.source :=
    inter_mem (e.open_source.mem_nhds hy) (e'.open_source.mem_nhds hy')
  obtain ⟨u, hu, huo, hyu⟩ := eventually_nhds_iff.1 (hg.and hs)
  refine ⟨u, huo.mem_nhds hyu, Measure.ext fun s hs ↦ ?_⟩
  have hsu : MeasurableSet (s ∩ u) := hs.inter huo.measurableSet
  have himage : e' '' (s ∩ u) = g • (e '' (s ∩ u)) := by
    rw [← image_smul, image_image]
    exact image_congr fun z hz ↦ (hu z hz.2).1
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    e.comapMeasure_apply_of_subset μ hsu fun z hz ↦ (hu z hz.2).2.1,
    e'.comapMeasure_apply_of_subset μ hsu fun z hz ↦ (hu z hz.2).2.2,
    himage, measure_smul]

end Overlap

variable [ContinuousConstSMul G X]

section Measure

variable (G) (M : Type*) [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [HereditarilyLindelofSpace M] [ChartedSpace X M] [HasGroupoid M (smulGroupoid G X)]

variable (μ) in
include G in
private theorem existsUnique_restrict_eq_comapMeasure_chartAt [SMulInvariantMeasure G X μ] :
    ∃! m : Measure M, ∀ x : M,
      m.restrict (chartAt X x).source = (chartAt X x).comapMeasure μ := by
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover (fun x : M ↦ (chartAt X x).source)
    fun x ↦ chart_source_mem_nhds X x
  simpa only [OpenPartialHomeomorph.comapMeasure_restrict_source] using
    existsUnique_restrict_eq (μ := fun x : M ↦ (chartAt X x).comapMeasure μ)
      (fun x ↦ (chartAt X x).open_source.measurableSet) ht hcover fun x _ y ↦
        restrict_eq_restrict_of_forall_nhds fun z hz ↦
          exists_nhds_comapMeasure_restrict_eq hz.1 hz.2 <|
            exists_smul_eventuallyEq_of_mem_maximalAtlas (G := G)
              ((smulGroupoid G X).chart_mem_maximalAtlas x)
              ((smulGroupoid G X).chart_mem_maximalAtlas y) hz.1 hz.2

variable (μ) in
/-- The measure on a (G, X)-manifold `M` obtained from a `G`-invariant measure `μ` on `X`: the
unique measure that every chart carries to `μ`. -/
noncomputable def smulGroupoidMeasure [SMulInvariantMeasure G X μ] : Measure M :=
  (existsUnique_restrict_eq_comapMeasure_chartAt G μ M).exists.choose

variable {M} [SMulInvariantMeasure G X μ]

/-- On the source of a chart of the maximal atlas, the measure of a (G, X)-manifold is the measure
pulled back through the chart. -/
theorem smulGroupoidMeasure_restrict_source {e : OpenPartialHomeomorph M X}
    (he : e ∈ (smulGroupoid G X).maximalAtlas M) :
    (smulGroupoidMeasure G μ M).restrict e.source = e.comapMeasure μ := by
  have hm := (existsUnique_restrict_eq_comapMeasure_chartAt G μ M).exists.choose_spec
  rw [← e.comapMeasure_restrict_source μ]
  refine restrict_eq_restrict_of_forall_nhds fun y hy ↦ ?_
  obtain ⟨u, hu, h⟩ := exists_nhds_comapMeasure_restrict_eq (μ := μ) (mem_chart_source X y) hy
    (mem_maximalAtlas_smulGroupoid_iff.1 he y hy)
  refine ⟨(chartAt X y).source ∩ u, inter_mem (chart_source_mem_nhds X y) hu, ?_⟩
  rw [← Measure.restrict_restrict_of_subset inter_subset_left, smulGroupoidMeasure, hm y,
    ← Measure.restrict_restrict_of_subset inter_subset_right, h,
    Measure.restrict_restrict_of_subset inter_subset_right]

/-- **Charts are measure preserving**: a chart of the maximal atlas carries the measure of a
(G, X)-manifold, restricted to the source, to `μ`, restricted to the target. -/
theorem map_restrict_smulGroupoidMeasure {e : OpenPartialHomeomorph M X}
    (he : e ∈ (smulGroupoid G X).maximalAtlas M) :
    ((smulGroupoidMeasure G μ M).restrict e.source).map e = μ.restrict e.target :=
  e.restrict_source_eq_comapMeasure_iff.1 (smulGroupoidMeasure_restrict_source G he)

/-- The measure of a measurable subset of the source of a chart is the `μ`-measure of its image. -/
theorem smulGroupoidMeasure_apply_of_subset {e : OpenPartialHomeomorph M X}
    (he : e ∈ (smulGroupoid G X).maximalAtlas M) {s : Set M} (hs : MeasurableSet s)
    (hse : s ⊆ e.source) : smulGroupoidMeasure G μ M s = μ (e '' s) := by
  rw [← Measure.restrict_eq_self _ hse, smulGroupoidMeasure_restrict_source G he,
    e.comapMeasure_apply_of_subset μ hs hse]

/-- **Uniqueness**: a measure that every preferred chart carries to `μ` is the measure of the
(G, X)-manifold. -/
theorem eq_smulGroupoidMeasure {m : Measure M}
    (h : ∀ x : M, (m.restrict (chartAt X x).source).map (chartAt X x) =
      μ.restrict (chartAt X x).target) : m = smulGroupoidMeasure G μ M :=
  (existsUnique_restrict_eq_comapMeasure_chartAt G μ M).unique
    (fun x ↦ (chartAt X x).restrict_source_eq_comapMeasure_iff.2 (h x))
    fun x ↦ smulGroupoidMeasure_restrict_source G ((smulGroupoid G X).chart_mem_maximalAtlas x)

/-- If `μ` is positive on nonempty open sets, then so is the measure of a (G, X)-manifold. -/
instance isOpenPosMeasure_smulGroupoidMeasure [μ.IsOpenPosMeasure] :
    (smulGroupoidMeasure G μ M).IsOpenPosMeasure where
  open_pos u hu := fun ⟨x, hx⟩ h ↦ by
    have hux : IsOpen ((chartAt X x).source ∩ u) := (chartAt X x).open_source.inter hu
    refine ((chartAt X x).isOpen_image_of_subset_source hux inter_subset_left).measure_ne_zero μ
      ⟨_, mem_image_of_mem _ ⟨mem_chart_source X x, hx⟩⟩ ?_
    rw [← smulGroupoidMeasure_apply_of_subset G ((smulGroupoid G X).chart_mem_maximalAtlas x)
      hux.measurableSet inter_subset_left]
    exact measure_mono_null inter_subset_right h

/-- If `μ` is locally finite, then so is the measure of a (G, X)-manifold. -/
instance isLocallyFiniteMeasure_smulGroupoidMeasure [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (smulGroupoidMeasure G μ M) where
  finiteAtNhds x := by
    set e := chartAt X x
    obtain ⟨v, hv, hvo, hvμ⟩ := μ.exists_isOpen_measure_lt_top (e x)
    refine ⟨e.source ∩ e ⁻¹' v, inter_mem (chart_source_mem_nhds X x)
      ((e.continuousAt (mem_chart_source X x)).preimage_mem_nhds (hvo.mem_nhds hv)), ?_⟩
    rw [smulGroupoidMeasure_apply_of_subset G ((smulGroupoid G X).chart_mem_maximalAtlas x)
      (e.isOpen_inter_preimage hvo).measurableSet inter_subset_left]
    exact (measure_mono (image_subset_iff.2 inter_subset_right)).trans_lt hvμ

/-- If `μ` has no atoms, then neither has the measure of a (G, X)-manifold. -/
instance nullSingletonClass_smulGroupoidMeasure [T1Space M] [NullSingletonClass μ] :
    NullSingletonClass (smulGroupoidMeasure G μ M) where
  measure_singleton x := by
    rw [smulGroupoidMeasure_apply_of_subset G ((smulGroupoid G X).chart_mem_maximalAtlas x)
      (measurableSet_singleton x) (singleton_subset_iff.2 (mem_chart_source X x)),
      image_singleton, measure_singleton]

/-- **The measure through a parametrisation.** Let `f : X → M` be a map that near each point of a
measurable set `s` is the inverse of a chart. If `f` is a measurable embedding on `s`, then
`f '' s` has the measure of `s`. For the projection onto a quotient and a fundamental domain `s`
this computes the total measure of the quotient. -/
theorem smulGroupoidMeasure_image_eq [HereditarilyLindelofSpace X] {f : X → M} {s : Set X}
    (hs : MeasurableSet s) (hfs : MeasurableEmbedding (s.domRestrict f))
    (hf : ∀ x ∈ s, ∃ e ∈ (smulGroupoid G X).maximalAtlas M, x ∈ e.target ∧ f =ᶠ[𝓝 x] e.symm) :
    smulGroupoidMeasure G μ M (f '' s) = μ s := by
  have key : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ u, MeasurableSet u → u ⊆ s → u ⊆ U →
      smulGroupoidMeasure G μ M (f '' u) = μ u := fun x hx ↦ by
    obtain ⟨e, he, hxe, hfe⟩ := hf x hx
    refine ⟨_, inter_mem (e.open_target.mem_nhds hxe) hfe, fun u hu hus hue ↦ ?_⟩
    have hfu : EqOn f e.symm u := fun y hy ↦ (hue hy).2
    have hmeas : MeasurableSet (f '' u) := by
      have := hfs.measurableSet_image' (hu.preimage measurable_subtypeVal)
      rwa [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hus] at this
    rw [smulGroupoidMeasure_apply_of_subset G he hmeas
        (image_subset_iff.2 fun y hy ↦ mem_preimage.2 (hfu hy ▸ e.map_target (hue hy).1)),
      image_image, image_congr fun y hy ↦ (congrArg e (hfu hy)).trans (e.right_inv (hue hy).1),
      image_id']
  choose! U hU h using key
  exact measure_image_eq_of_locally_eq hs hfs hU h

end Measure

/-- **Invariance under isomorphisms**: a homeomorphism between (G, X)-manifolds that is given near
each point by an element of `G` in the preferred charts preserves the measures. -/
theorem measurePreserving_smulGroupoidMeasure (G : Type*) [Group G] [MulAction G X]
    [ContinuousConstSMul G X] [SMulInvariantMeasure G X μ]
    {M N : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [HereditarilyLindelofSpace M] [ChartedSpace X M] [HasGroupoid M (smulGroupoid G X)]
    [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N] [HereditarilyLindelofSpace N]
    [ChartedSpace X N] [HasGroupoid N (smulGroupoid G X)] (h : M ≃ₜ N)
    (hh : ∀ x : M, ∃ g : G, (fun y ↦ chartAt X (h x) (h y)) =ᶠ[𝓝 x] fun y ↦ g • chartAt X x y) :
    MeasurePreserving h (smulGroupoidMeasure G μ M) (smulGroupoidMeasure G μ N) := by
  refine ⟨h.measurable, eq_smulGroupoidMeasure G fun y ↦ ?_⟩
  -- The chart at `y` composed with `h` is a chart of the maximal atlas of `M`.
  set e := h.toOpenPartialHomeomorph ≫ₕ chartAt X y with he_def
  have he : e ∈ (smulGroupoid G X).maximalAtlas M := by
    refine mem_maximalAtlas_smulGroupoid_iff.2 fun x hx ↦ ?_
    obtain ⟨g, hg⟩ := hh x
    obtain ⟨g', hg'⟩ := exists_smul_eventuallyEq_chartAt (G := G) (chart_mem_atlas X y)
      (y := h x) (by simpa [he_def] using hx)
    refine ⟨g' * g, ?_⟩
    filter_upwards [hg, h.continuous.continuousAt.eventually hg'] with z hz hz'
    simp only [he_def, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, hz', hz, mul_smul]
  have hs : e.source = h ⁻¹' (chartAt X y).source := by simp [he_def]
  have ht : e.target = (chartAt X y).target := by simp [he_def]
  rw [Measure.restrict_map h.measurable (chartAt X y).open_source.measurableSet, ← hs, ← ht,
    ← map_restrict_smulGroupoidMeasure G he]
  refine AEMeasurable.map_map_of_aemeasurable ?_ h.measurable.aemeasurable
  rw [hs, ← Measure.restrict_map h.measurable (chartAt X y).open_source.measurableSet]
  exact (chartAt X y).aemeasurable_restrict_source _

end TauCeti
