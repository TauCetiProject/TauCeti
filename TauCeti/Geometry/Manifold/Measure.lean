/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.Boundary.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.LocallyNull
import TauCeti.MeasureTheory.Measure.PartialEquiv

/-!
# Null sets on manifolds

This file defines chartwise nullity for subsets of a charted manifold, without installing a
measurable structure on the manifold itself.  The definition is independent of the choice of Haar
measure on the model and has the usual subset and countable-union closure properties. On a
manifold with a finite-dimensional model a null set has empty interior, so its complement is
dense; this is how Sard's theorem produces regular values. If the model is moreover nontrivial,
every countable set is null. With a finite-dimensional model, nullity is local
(`TauCeti.isNullSet_iff_forall_exists_nhds`): it can be checked on a neighbourhood of each point,
with no countability assumption on the manifold.

Nullity of an image `f '' s` under a map between manifolds can be checked on coordinate
expressions (`TauCeti.isNullSet_image_of_forall_addHaar_image_extChartAt`): when the source is
Lindelöf, it suffices that every coordinate expression
`extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm` sends the chart image of the points of `s` seen by
both charts to a Haar-null set. This is how Sard-type statements about maps between normed spaces
pass to manifolds. Likewise, for an open set `U ⊆ M` and an open partial homeomorphism `φ`, the
extended-chart domain `(φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U` differs from its interior only
along the Haar-null boundary of `range I`
(`OpenPartialHomeomorph.measure_diff_interior_extend_eq_zero`,
`OpenPartialHomeomorph.measure_restrict_interior_extend_eq`). Consequently a subset of an open set
on which a map `u` to another manifold is continuous is null once, for every pair of preferred
charts, almost every point of the interior of the chart overlap lies outside its chart image
(`TauCeti.isNullSet_of_forall_ae_extChartAt_symm_notMem`).
-/

public section

open Set
open MeasureTheory
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A set is null on a manifold when its image in every extended chart is null for every Haar
measure on the model.  This definition needs no measurable structure on the manifold itself. -/
def IsNullSet (I : ModelWithCorners ℝ E H) [MeasurableSpace E] [hE : BorelSpace E]
    (s : Set M) : Prop :=
  let _ : BorelSpace E := hE
  ∀ x : M, ∀ (μ : Measure E) [μ.IsAddHaarMeasure],
    μ (extChartAt I x '' (s ∩ (extChartAt I x).source)) = 0

/-- The chartwise characterization of `IsNullSet`. -/
theorem isNullSet_iff (I : ModelWithCorners ℝ E H) [MeasurableSpace E] [hE : BorelSpace E]
    (s : Set M) :
    IsNullSet I s ↔ ∀ x : M, ∀ (μ : Measure E) [μ.IsAddHaarMeasure],
      μ (extChartAt I x '' (s ∩ (extChartAt I x).source)) = 0 := by
  rfl

/-- The chartwise nullity statement for a null set at a point and Haar measure. -/
theorem IsNullSet.chartwise {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [BorelSpace E]
    {s : Set M} (hs : IsNullSet I s) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (extChartAt I x '' (s ∩ (extChartAt I x).source)) = 0 :=
  (isNullSet_iff I s).1 hs x μ

/-- If `A \ (extChartAt I α).source` is a null set, then in every preferred chart `β` and for every
Haar measure `μ`, almost every point `y` outside the coordinate image of the chart overlap either
lies outside `(extChartAt I β).target` or maps under `(extChartAt I β).symm` outside `A`. -/
theorem IsNullSet.ae_extChartAt_symm_notMem_of_sdiff_source {I : ModelWithCorners ℝ E H}
    [MeasurableSpace E] [BorelSpace E] {A : Set M} {α : M}
    (hs : IsNullSet I (A \ (extChartAt I α).source)) (β : M)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ y ∂μ, y ∉ (extChartAt I β) '' ((extChartAt I β).source ∩ (extChartAt I α).source) →
      y ∈ (extChartAt I β).target → (extChartAt I β).symm y ∉ A := by
  have hs' := (PartialEquiv.measure_image_setOf_not_inter_source_eq_zero_iff
    (extChartAt I β) μ (p := fun x ↦ x ∉ A \ (extChartAt I α).source)).mp (by
      simpa only [not_not, ofPred_mem_eq] using hs.chartwise β μ)
  rw [(extChartAt I β).image_source_inter_eq']
  filter_upwards [hs'] with y hy ho ht hA
  exact hy ht ⟨hA, fun ha ↦ ho ⟨ht, ha⟩⟩

/-- A subset of a null set is null. -/
theorem IsNullSet.mono {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [hE : BorelSpace E]
    {s t : Set M} (ht : IsNullSet I t) (hst : s ⊆ t) : IsNullSet I s := by
  rw [isNullSet_iff] at ht ⊢
  intro x μ hμ
  apply measure_mono_null _ (ht x μ)
  exact image_mono (inter_subset_inter_left _ hst)

/-- The empty set is null. -/
@[simp]
theorem isNullSet_empty {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [BorelSpace E] :
    IsNullSet I (∅ : Set M) := by
  simp [isNullSet_iff]

/-- The union of two null sets is null. -/
theorem IsNullSet.union {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [hE : BorelSpace E]
    {s t : Set M} (hs : IsNullSet I s) (ht : IsNullSet I t) : IsNullSet I (s ∪ t) := by
  rw [isNullSet_iff] at hs ht ⊢
  intro x μ hμ
  rw [union_inter_distrib_right, image_union]
  exact measure_union_null (hs x μ) (ht x μ)

/-- A countable union of null sets is null. -/
theorem IsNullSet.iUnion {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [hE : BorelSpace E]
    {ι : Sort*} [Countable ι] {s : ι → Set M} (hs : ∀ i, IsNullSet I (s i)) :
    IsNullSet I (⋃ i, s i) := by
  rw [isNullSet_iff]
  intro x μ hμ
  rw [iUnion_inter, image_iUnion]
  exact measure_iUnion_null fun i ↦ (hs i).chartwise x μ

/-- A union of null sets indexed by a countable set is null. -/
theorem IsNullSet.biUnion {I : ModelWithCorners ℝ E H} [MeasurableSpace E] [hE : BorelSpace E]
    {ι : Type*} {t : Set ι} (ht : t.Countable) {s : ι → Set M}
    (hs : ∀ i ∈ t, IsNullSet I (s i)) : IsNullSet I (⋃ i ∈ t, s i) := by
  have := ht.to_subtype
  rw [biUnion_eq_iUnion]
  exact IsNullSet.iUnion fun i ↦ hs i i.property

/-- **Nullity is local.** On a manifold with a finite-dimensional model, a set is null exactly
when each of its points has a neighbourhood meeting it in a null set. No countability assumption
on the manifold is needed, since each chart source is second countable. -/
theorem isNullSet_iff_forall_exists_nhds {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Set M} :
    IsNullSet I s ↔ ∀ x ∈ s, ∃ U ∈ 𝓝 x, IsNullSet I (s ∩ U) := by
  refine ⟨fun hs x _ ↦ ⟨univ, Filter.univ_mem, by rwa [inter_univ]⟩, fun h ↦ ?_⟩
  choose! U hU hsU using h
  have := I.secondCountableTopology
  refine (isNullSet_iff I s).2 fun x₀ μ _ ↦ ?_
  have := (chartAt H x₀).secondCountableTopology_source
  -- The part of `s` in the chart source is Lindelöf, so its image is null once it is locally so.
  have hL : IsLindelof ((chartAt H x₀).source ∩ s) := by
    simpa only [Subtype.image_preimage_coe] using
      (HereditarilyLindelofSpace.isLindelof ((↑) ⁻¹' s : Set (chartAt H x₀).source)).image
        continuous_subtypeVal
  rw [extChartAt_source, inter_comm]
  refine measure_image_null_of_locally_null hL fun x hx ↦ ⟨(chartAt H x₀).source ∩ s ∩ U x,
    inter_mem_nhdsWithin _ (hU x hx.2), ?_⟩
  refine measure_mono_null (image_mono fun y hy ↦ ?_) ((hsU x hx.2).chartwise x₀ μ)
  exact ⟨⟨hy.1.2, hy.2⟩, by rw [extChartAt_source]; exact hy.1.1⟩

/-- A countable subset of a manifold with a nontrivial finite-dimensional model is null. -/
theorem _root_.Set.Countable.isNullSet {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {s : Set M} (hs : s.Countable) :
    IsNullSet I s := by
  rw [isNullSet_iff]
  intro x μ _
  exact ((hs.mono inter_subset_left).image _).measure_zero μ

/-- On a manifold with a finite-dimensional model, a null set has empty interior. -/
theorem IsNullSet.interior_eq_empty {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Set M} (hs : IsNullSet I s) : interior s = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
  -- The chart image of `s` near `y` is a neighbourhood of the chart image of `y` in `range I`.
  have himage : extChartAt I y '' (s ∩ (extChartAt I y).source) ∈
      𝓝[range I] extChartAt I y y := by
    rw [← map_extChartAt_nhds]
    exact Filter.image_mem_map
      (Filter.inter_mem (mem_interior_iff_mem_nhds.1 hy) (extChartAt_source_mem_nhds y))
  obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 himage
  -- As `range I` lies in the closure of its interior, that neighbourhood contains an open set.
  obtain ⟨z, hz⟩ := mem_closure_iff_nhds.1 (I.range_subset_closure_interior (mem_range_self _))
    (interior U) (interior_mem_nhds.2 hU)
  have hpos := (isOpen_interior.inter isOpen_interior).measure_pos
    (Measure.addHaar : Measure E) ⟨z, hz⟩
  refine hpos.ne' (measure_mono_null ?_ (hs.chartwise y Measure.addHaar))
  exact fun w hw ↦ hUsub ⟨interior_subset hw.1, interior_subset hw.2⟩

/-- On a manifold with a finite-dimensional model, the complement of a null set is dense. -/
theorem IsNullSet.dense_compl {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Set M} (hs : IsNullSet I s) : Dense sᶜ :=
  interior_eq_empty_iff_dense_compl.1 hs.interior_eq_empty

/-- The intrinsic boundary of any finite-dimensional real manifold is chartwise null.
No measurable structure on the manifold itself is required. -/
theorem isNullSet_boundary {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] : IsNullSet I (I.boundary M) := by
  rw [isNullSet_iff]
  intro x μ hμ
  refine measure_mono_null ?_ (I.convex_range.addHaar_frontier μ)
  rintro y ⟨z, hz, rfl⟩
  have hsource : z ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using hz.2
  exact (ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range one_ne_zero
    (IsManifold.chart_mem_maximalAtlas x) hsource).mp hz.1

omit [ChartedSpace H M] in
/-- For an open subset `U` of `M`, the subset `(φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U` of a
finite-dimensional real model space differs from its interior only within `frontier (range I)`, so
the difference has additive Haar measure zero. -/
theorem _root_.OpenPartialHomeomorph.measure_diff_interior_extend_eq_zero
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : OpenPartialHomeomorph M H) {U : Set M} (hU : IsOpen U)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (((φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U) \
      interior ((φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U)) = 0 := by
  set W := I.symm ⁻¹' (φ.target ∩ φ.symm ⁻¹' U)
  have hWo : IsOpen W := (φ.isOpen_inter_preimage_symm hU).preimage I.continuous_symm
  have hV : (φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U = W ∩ range I := by
    ext z; simp only [W, OpenPartialHomeomorph.extend_target,
      OpenPartialHomeomorph.extend_coe_symm, mem_inter_iff, mem_preimage, Function.comp_apply]
    tauto
  refine measure_mono_null (fun z ⟨hzV, hzint⟩ ↦ ?_) (I.convex_range.addHaar_frontier μ)
  rw [hV] at hzV hzint; rw [interior_inter, hWo.interior_eq] at hzint
  exact ⟨subset_closure hzV.2, fun hzr ↦ hzint ⟨hzV.1, hzr⟩⟩

omit [ChartedSpace H M] in
/-- Restricting an additive Haar measure on a finite-dimensional real model space to the interior
of `(φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U` for open `U` agrees with restricting to the full
set up to `frontier (range I)`. -/
theorem _root_.OpenPartialHomeomorph.measure_restrict_interior_extend_eq
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : OpenPartialHomeomorph M H) {U : Set M} (hU : IsOpen U)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.restrict (interior ((φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U)) =
      μ.restrict ((φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U) :=
  Measure.restrict_congr_set (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 interior_subset, measure_empty],
    φ.measure_diff_interior_extend_eq_zero hU μ⟩)

section ChartNull

variable {H' N : Type*} [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u : M → N} {s A : Set M}

/-- A subset `A` of an open set `s` on which `u` is continuous is null as soon as, for one additive
Haar measure `μ` on the model and every pair of preferred charts at `a ∈ M` and `b ∈ N`, almost
every point of the interior of the chart overlap is sent outside `A` by the inverse chart at `a`. -/
theorem isNullSet_of_forall_ae_extChartAt_symm_notMem
    (hAs : A ⊆ s) (hs : IsOpen s) (hu : ContinuousOn u s) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hA : ∀ (a : M) (b : N), ∀ᵐ z ∂μ.restrict (interior ((extChartAt I a).target ∩
      (extChartAt I a).symm ⁻¹' (s ∩ u ⁻¹' (chartAt H' b).source))),
        (extChartAt I a).symm z ∉ A) : IsNullSet I A := by
  rw [isNullSet_iff]
  intro a ν _
  -- The boundary of the overlap is null, and countably many target charts cover its interior.
  let e := extChartAt I a
  let W := e.target ∩ e.symm ⁻¹' s
  let V (b : N) := interior W ∩ (u ∘ e.symm) ⁻¹' (chartAt H' b).source
  have hVo (b : N) : IsOpen (V b) :=
    (hu.comp ((continuousOn_extChartAt_symm a).mono (interior_subset.trans inter_subset_left))
      fun _ hz ↦ (interior_subset hz).2).isOpen_inter_preimage
        isOpen_interior (chartAt H' b).open_source
  have hVsub (b : N) : V b ⊆ interior (e.target ∩ e.symm ⁻¹' (s ∩ u ⁻¹' (chartAt H' b).source)) :=
    interior_maximal (fun _ hz ↦ ⟨(interior_subset hz.1).1, (interior_subset hz.1).2, hz.2⟩)
      (hVo b)
  have hVnull (b : N) : ν (V b ∩ e.symm ⁻¹' A) = 0 := by
    apply Measure.absolutelyContinuous_isAddHaarMeasure ν μ
    have h := (ae_restrict_iff' isOpen_interior.measurableSet).1 (hA a b)
    refine measure_mono_null (t := {z | z ∈ _ → e.symm z ∉ A}ᶜ) ?_ (mem_ae_iff.1 h)
    exact fun z hz hi ↦ hi (hVsub b hz.1) hz.2
  obtain ⟨B, hB, hBcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hWnull : ν (W \ interior W) = 0 := (chartAt H a).measure_diff_interior_extend_eq_zero hs ν
  refine measure_mono_null ?_ (measure_union_null hWnull
    ((measure_biUnion_null_iff hB).2 fun b _ ↦ hVnull b))
  rintro z ⟨x, ⟨hxA, hxe⟩, rfl⟩
  have hzx : e.symm (e x) = x := e.left_inv hxe
  have hzW : e x ∈ W := ⟨e.map_source hxe, by simpa only [mem_preimage, hzx] using hAs hxA⟩
  by_cases hzi : e x ∈ interior W
  · have hzV : e x ∈ V (u x) := ⟨hzi, by
      simpa only [mem_preimage, Function.comp_apply, hzx] using mem_chart_source H' (u x)⟩
    have hmem : e x ∈ ⋃ b, V b := mem_iUnion.2 ⟨u x, hzV⟩
    obtain ⟨b, hb, hzVb⟩ := mem_iUnion₂.1 (hBcov ▸ hmem)
    have hpre : e x ∈ e.symm ⁻¹' A := by rwa [mem_preimage, hzx]
    exact Or.inr (mem_iUnion₂.2 ⟨b, hb, hzVb, hpre⟩)
  · exact Or.inl ⟨hzW, hzi⟩

end ChartNull

section Image

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {f : M → N} {s : Set M}

/-- **Nullity of an image is read in coordinates.** Let `M` be Lindelöf. Suppose that for every
chart at `x₀` of `M` and every chart at `y₀` of `N`, the coordinate expression
`extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm` sends the chart image of the points of `s` lying in
both charts to a set that is null for every Haar measure. Then `f '' s` is null in `N`.

No regularity of `f` is assumed, and both manifolds may have boundary or corners. -/
theorem isNullSet_image_of_forall_addHaar_image_extChartAt [LindelofSpace M]
    (h : ∀ (x₀ : M) (y₀ : N) (μ : Measure E') [μ.IsAddHaarMeasure],
      μ ((extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) ''
        (extChartAt I x₀ '' (s ∩ (chartAt H x₀).source ∩ f ⁻¹' (chartAt H' y₀).source))) = 0) :
    IsNullSet J (f '' s) := by
  obtain ⟨t, htc, -, hcover⟩ := isLindelof_univ.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x _ ↦ chart_source_mem_nhds H x
  have hst : s = ⋃ x ∈ t, s ∩ (chartAt H x).source := by
    rw [← inter_iUnion₂, eq_comm, inter_eq_left]
    exact (subset_univ s).trans hcover
  rw [hst, image_iUnion₂]
  refine IsNullSet.biUnion htc fun x₀ _ ↦ (isNullSet_iff J _).2 fun y₀ μ _ ↦ ?_
  convert h x₀ y₀ μ using 2
  -- On the source of the chart at `x₀`, the inverse chart undoes the chart.
  rw [extChartAt_source, ← image_inter_preimage, image_image, image_image]
  refine image_congr fun x hx ↦ ?_
  have hx' : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hx.1.2
  simp only [Function.comp_apply, (extChartAt I x₀).left_inv hx']

end Image

end TauCeti
