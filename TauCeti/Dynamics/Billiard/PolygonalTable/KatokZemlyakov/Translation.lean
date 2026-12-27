/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Chart
public import TauCeti.Geometry.Manifold.Translation.Groupoid
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The translation atlas of the Katok–Zemlyakov surface

The points of the Katok–Zemlyakov surface `S_P` over the vertices of the table `P` are its *vertex
points*. On their complement the charts of
`TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Chart` form an atlas: `x ↦ g x` on the copy
`g` of the interior, and the union of a half-disc in the copy `g` and one in the copy `g σ_S` around
the points over the side `S`. Its transition maps are locally translations. The reflection group of
the table may be infinite.

## Main definitions

* `TauCeti.PolygonalTable.vertexPoints`: the points of the surface over the vertices of the table.
* `TauCeti.PolygonalTable.regularCharts`: the charts on the copies of the interior and at the sides.
* `TauCeti.PolygonalTable.chartedSpaceComplVertexPoints`: the atlas on the complement of the vertex
  points.

## Main results

* `TauCeti.PolygonalTable.hasGroupoid_compl_vertexPoints`: it is a translation atlas.
* `TauCeti.PolygonalTable.IsDevelopingOn.exists_eventuallyEq_chartAt`: a developing function differs
  from the charts locally by a constant.
* `TauCeti.PolygonalTable.mem_maximalAtlas_of_mem_regularCharts`: the charts on the copies of the
  interior and at the sides belong to the maximal translation atlas.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open Set Topology Filter

namespace TauCeti.PolygonalTable

variable (T : PolygonalTable)

/-! ### The vertex points -/

/-- The **vertex points** of the Katok–Zemlyakov surface: the points over the vertices of the
table. -/
def vertexPoints : Set T.KatokZemlyakovSurface :=
  {p | (T.mirrorStructure.proj p : ℂ) ∈ T.vertexSet}

variable {T}

/-- A point of the surface is a vertex point exactly when it lies over a vertex of the table. -/
theorem mem_vertexPoints_iff {p : T.KatokZemlyakovSurface} :
    p ∈ T.vertexPoints ↔ (T.mirrorStructure.proj p : ℂ) ∈ T.vertexSet :=
  Iff.rfl

/-- The point `[g, x]` is a vertex point exactly when `x` is a vertex of the table. -/
@[simp]
theorem point_mem_vertexPoints {g : T.reflectionGroup} {x : T.carrier} :
    T.mirrorStructure.point g x ∈ T.vertexPoints ↔ (x : ℂ) ∈ T.vertexSet := by
  rw [mem_vertexPoints_iff, MirrorStructure.proj_point]

/-- Relabelling the copies preserves the vertex points. -/
@[simp]
theorem smul_mem_vertexPoints {h : T.reflectionGroup} {p : T.KatokZemlyakovSurface} :
    h • p ∈ T.vertexPoints ↔ p ∈ T.vertexPoints := by
  rw [mem_vertexPoints_iff, mem_vertexPoints_iff, MirrorStructure.proj_smul]

variable (T)

/-- The set of vertex points is closed. -/
theorem isClosed_vertexPoints : IsClosed T.vertexPoints :=
  T.finite_vertexSet.isClosed.preimage
    (continuous_subtypeVal.comp T.mirrorStructure.continuous_proj)

/-- The complement of the vertex points is open. -/
theorem isOpen_compl_vertexPoints : IsOpen T.vertexPointsᶜ :=
  T.isClosed_vertexPoints.isOpen_compl

/-- The Katok–Zemlyakov surface of a rational table has finitely many vertex points. -/
theorem finite_vertexPoints [Finite T.reflectionGroup] : T.vertexPoints.Finite := by
  have hfin : {x : T.carrier | (x : ℂ) ∈ T.vertexSet}.Finite :=
    T.finite_vertexSet.preimage Subtype.val_injective.injOn
  refine ((finite_univ (α := T.reflectionGroup)).image2 T.mirrorStructure.point hfin).subset ?_
  intro p hp
  induction p using MirrorStructure.Unfolding.induction_on with
  | point g x => exact ⟨g, mem_univ g, x, point_mem_vertexPoints.1 hp, rfl⟩

/-- There are points of the surface that are not vertex points. -/
instance instNonemptyComplVertexPoints : Nonempty ↥T.vertexPointsᶜ := by
  obtain ⟨w, hw⟩ := T.nonempty_interior
  refine ⟨T.mirrorStructure.point 1 ⟨w, interior_subset hw⟩, fun h => ?_⟩
  exact Set.disjoint_left.1 disjoint_interior_frontier hw
    (T.vertexSet_subset_frontier (point_mem_vertexPoints.1 h))

/-! ### The translation atlas -/

/-- The charts of the Katok–Zemlyakov surface on the copies of the interior of the table and at its
sides. -/
noncomputable def regularCharts : Set (OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ) :=
  range interiorChart ∪
    {e | ∃ (g : T.reflectionGroup) (s : T.Side) (W : Set ℂ) (hW : IsSideNhd s W),
      e = sideChart g hW}

variable {T}

/-- A regular chart is the chart on a copy of the interior or a chart at a side. -/
theorem mem_regularCharts_iff {e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ} :
    e ∈ T.regularCharts ↔ (∃ g : T.reflectionGroup, interiorChart g = e) ∨
      ∃ (g : T.reflectionGroup) (s : T.Side) (W : Set ℂ) (hW : IsSideNhd s W),
        e = sideChart g hW :=
  Iff.rfl

/-- The charts on the copies of the interior are regular charts. -/
theorem interiorChart_mem_regularCharts (g : T.reflectionGroup) :
    interiorChart g ∈ T.regularCharts :=
  .inl ⟨g, rfl⟩

/-- The charts at the sides are regular charts. -/
theorem sideChart_mem_regularCharts (g : T.reflectionGroup) {s : T.Side} {W : Set ℂ}
    (hW : IsSideNhd s W) : sideChart g hW ∈ T.regularCharts :=
  .inr ⟨g, s, W, hW, rfl⟩

/-- Regular charts are developing. -/
theorem isDevelopingOn_of_mem_regularCharts {e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ}
    (he : e ∈ T.regularCharts) : IsDevelopingOn e e.source := by
  obtain ⟨g, rfl⟩ | ⟨g, s, W, hW, rfl⟩ := he
  · exact isDevelopingOn_interiorChart g
  · exact isDevelopingOn_sideChart g hW

/-- Every point that is not a vertex point lies in the domain of a regular chart. -/
theorem exists_mem_regularCharts {q : T.KatokZemlyakovSurface} (hq : q ∉ T.vertexPoints) :
    ∃ e ∈ T.regularCharts, q ∈ e.source := by
  induction q using MirrorStructure.Unfolding.induction_on with
  | point g x =>
    rw [point_mem_vertexPoints] at hq
    by_cases hx : (x : ℂ) ∈ interior T.carrier
    · exact ⟨_, interiorChart_mem_regularCharts g, point_mem_source_interiorChart.2 ⟨rfl, hx⟩⟩
    · obtain ⟨s, hs, -⟩ :=
        T.existsUnique_mem_sideInterior ((mem_frontier_iff_notMem_interior x.property).2 hx) hq
      obtain ⟨r, hr, hW⟩ := exists_isSideNhd_ball hs
      exact ⟨_, sideChart_mem_regularCharts g hW,
        (point_mem_source_sideChart hW).2 (.inl ⟨rfl, Metric.mem_ball_self hr⟩)⟩

/-- The domain of a regular chart contains no vertex point. -/
theorem notMem_vertexPoints_of_mem_source {e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ}
    (he : e ∈ T.regularCharts) {p : T.KatokZemlyakovSurface} (hp : p ∈ e.source) :
    p ∉ T.vertexPoints := by
  induction p using MirrorStructure.Unfolding.induction_on with
  | point k x =>
    rw [point_mem_vertexPoints]
    intro hx
    have hi : (x : ℂ) ∉ interior T.carrier := fun hi =>
      Set.disjoint_left.1 disjoint_interior_frontier hi (T.vertexSet_subset_frontier hx)
    have hs (s : T.Side) : (x : ℂ) ∉ T.sideInterior s := fun hs =>
      Set.disjoint_left.1 (T.disjoint_sideInterior_vertexSet s) hs hx
    obtain ⟨g, rfl⟩ | ⟨g, s, W, hW, rfl⟩ := mem_regularCharts_iff.1 he
    · exact hi (point_mem_source_interiorChart.1 hp).2
    · obtain ⟨-, h⟩ | ⟨-, h⟩ := (point_mem_source_sideChart hW).1 hp
      · exact (hW.mem_interior_or_mem_sideInterior h x.property).elim hi (hs s)
      · exact (hW.mem_interior_or_mem_sideInterior_of_reflection h x.property).elim hi (hs s)

variable (T) in
/-- The restriction of a chart of the surface to the complement of the vertex points. -/
noncomputable def restrictChart (e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ) :
    OpenPartialHomeomorph ↥T.vertexPointsᶜ ℂ :=
  e.subtypeRestr (s := ⟨T.vertexPointsᶜ, T.isOpen_compl_vertexPoints⟩)
    T.instNonemptyComplVertexPoints

/-- The restriction of a chart has the same values. -/
@[simp]
theorem restrictChart_apply (e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ)
    (y : ↥T.vertexPointsᶜ) : T.restrictChart e y = e y :=
  congrFun (e.subtypeRestr_coe (s := ⟨T.vertexPointsᶜ, T.isOpen_compl_vertexPoints⟩)
    T.instNonemptyComplVertexPoints) y

/-- The domain of the restriction of a chart. -/
@[simp]
theorem mem_source_restrictChart {e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ}
    {y : ↥T.vertexPointsᶜ} : y ∈ (T.restrictChart e).source ↔ ↑y ∈ e.source :=
  Set.ext_iff.1 (e.subtypeRestr_source (s := ⟨T.vertexPointsᶜ, T.isOpen_compl_vertexPoints⟩)
    T.instNonemptyComplVertexPoints) y

variable (T) in
/-- **The atlas of the Katok–Zemlyakov surface on the complement of the vertex points**: its charts
are the charts on the copies of the interior and the charts at the sides. -/
noncomputable instance chartedSpaceComplVertexPoints : ChartedSpace ℂ ↥T.vertexPointsᶜ where
  atlas := T.restrictChart '' T.regularCharts
  chartAt q := T.restrictChart (exists_mem_regularCharts q.property).choose
  mem_chart_source q :=
    mem_source_restrictChart.2 (exists_mem_regularCharts q.property).choose_spec.2
  chart_mem_atlas q := mem_image_of_mem _ (exists_mem_regularCharts q.property).choose_spec.1

/-- The charts of the atlas on the complement of the vertex points are the restrictions of the
regular charts. -/
theorem mem_atlas_compl_vertexPoints_iff {e : OpenPartialHomeomorph ↥T.vertexPointsᶜ ℂ} :
    e ∈ atlas ℂ ↥T.vertexPointsᶜ ↔ ∃ e₀ ∈ T.regularCharts, T.restrictChart e₀ = e := by
  rfl

/-- The preferred charts on the complement of the vertex points are restrictions of regular
charts. -/
theorem exists_chartAt_eq_restrictChart (q : ↥T.vertexPointsᶜ) :
    ∃ e ∈ T.regularCharts, ↑q ∈ e.source ∧ chartAt ℂ q = T.restrictChart e :=
  have h := (exists_mem_regularCharts q.property).choose_spec
  ⟨_, h.1, h.2, by rfl⟩

/-- **The transition maps between the charts of the Katok–Zemlyakov surface are locally
translations.** -/
instance hasGroupoid_compl_vertexPoints :
    HasGroupoid ↥T.vertexPointsᶜ (translationGroupoid ℂ) where
  compatible := by
    intro _ _ h h'
    obtain ⟨e, he, rfl⟩ := mem_atlas_compl_vertexPoints_iff.1 h
    obtain ⟨e', he', rfl⟩ := mem_atlas_compl_vertexPoints_iff.1 h'
    refine mem_translationGroupoid_iff.2 fun z hz => ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
    obtain ⟨hz, hz'⟩ := hz
    have hq := (T.restrictChart e).map_target hz
    obtain ⟨c, hc⟩ := (isDevelopingOn_of_mem_regularCharts he').exists_eventuallyEq_add
      (isDevelopingOn_of_mem_regularCharts he) (mem_source_restrictChart.1 hz')
      (mem_source_restrictChart.1 hq)
    refine ⟨c, ?_⟩
    filter_upwards [(T.restrictChart e).open_target.mem_nhds hz,
      ((T.restrictChart e).symm.continuousAt hz).eventually
        (continuous_subtypeVal.continuousAt.eventually hc)] with w hw hwc
    rw [OpenPartialHomeomorph.trans_apply, restrictChart_apply, hwc, ← restrictChart_apply e,
      OpenPartialHomeomorph.right_inv _ hw]

/-- **A developing function differs from the charts of the surface locally by a constant.** -/
theorem IsDevelopingOn.exists_eventuallyEq_chartAt {f : T.KatokZemlyakovSurface → ℂ}
    {V : Set T.KatokZemlyakovSurface} (hf : IsDevelopingOn f V) {q : ↥T.vertexPointsᶜ}
    (hq : ↑q ∈ V) :
    ∃ c : ℂ, (fun y : ↥T.vertexPointsᶜ => f y) =ᶠ[𝓝 q] fun y => c + chartAt ℂ q y := by
  obtain ⟨e, he, hqe, hchart⟩ := exists_chartAt_eq_restrictChart q
  obtain ⟨c, hc⟩ := hf.exists_eventuallyEq_add (isDevelopingOn_of_mem_regularCharts he) hq hqe
  refine ⟨c, ?_⟩
  filter_upwards [continuous_subtypeVal.continuousAt.eventually hc] with y hy
  rw [hy, hchart, restrictChart_apply]

/-- A chart on the complement of the vertex points that is given by a developing function belongs to
the maximal translation atlas. -/
theorem IsDevelopingOn.mem_maximalAtlas {f : T.KatokZemlyakovSurface → ℂ}
    {V : Set T.KatokZemlyakovSurface} (hf : IsDevelopingOn f V)
    {e : OpenPartialHomeomorph ↥T.vertexPointsᶜ ℂ} (he : ∀ y ∈ e.source, ↑y ∈ V ∧ e y = f y) :
    e ∈ (translationGroupoid ℂ).maximalAtlas ↥T.vertexPointsᶜ := by
  refine mem_maximalAtlas_translationGroupoid_iff.2 fun y hy => ?_
  obtain ⟨c, hc⟩ := hf.exists_eventuallyEq_chartAt (he y hy).1
  refine ⟨c, ?_⟩
  filter_upwards [hc, e.open_source.mem_nhds hy] with z hz hze
  rw [(he z hze).2, hz]

/-- The restriction of a regular chart to the complement of the vertex points belongs to the maximal
translation atlas. -/
theorem mem_maximalAtlas_of_mem_regularCharts
    {e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ} (he : e ∈ T.regularCharts) :
    T.restrictChart e ∈ (translationGroupoid ℂ).maximalAtlas ↥T.vertexPointsᶜ :=
  (translationGroupoid ℂ).subset_maximalAtlas (mem_atlas_compl_vertexPoints_iff.2 ⟨e, he, rfl⟩)

end TauCeti.PolygonalTable
