/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Perfect
public import Mathlib.Basic.Countable.Small
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# Transporting local statements through charts

A function `k` on a charted space is read in the preferred chart at `x` as
`k ∘ (chartAt H x).symm`, near the coordinate `chartAt H x x`. This file records how such
representatives transform: under a change of chart, under composition with a continuous map
between charted spaces, and how punctured neighbourhoods are carried by the inverse chart. These
are the facts needed to read a local notion of one variable (meromorphy, orders, ...) on a
charted space in its preferred charts and to check that it is well behaved. Some global properties
of the model space also pass to the charted space: being discrete, so that a compact charted space
is finite, having no isolated points, having no countable
set with nonempty interior, being Hausdorff locally, first countability, and, for a Lindelöf charted
space, second countability and smallness. A property of charts that is local in the sense that it
holds on a chart as soon as it holds near every point of its source holds on a whole family of
charts exactly when it holds on a covering subfamily; this is how a notion defined in the preferred
charts is shown to be independent of the atlas. Finally, a chart at every point gives an atlas, and
the charts of an open subspace extend to the whole space, so an atlas is assembled from an atlas of
an open subspace and charts at the remaining points.

## Main results

* `TauCeti.tendsto_chartAt_symm_nhdsNE`: the inverse of the chart at `x` maps punctured
  neighbourhoods of `chartAt H x x` into punctured neighbourhoods of `x`.
* `TauCeti.tendsto_chartAt_nhdsNE`: conversely, the chart at `x` maps punctured neighbourhoods of
  `x` into punctured neighbourhoods of `chartAt H x x`.
* `TauCeti.comp_symm_eventuallyEq_comp_chartAt_symm_comp`: the representative of `k` in a chart `e`
  at `x` is its representative in the preferred chart composed with the transition map.
* `TauCeti.comp_comp_chartAt_symm_eventuallyEq`: the representative of `k ∘ φ` is the
  representative of `k` composed with the representative of `φ`.
* `TauCeti.forall_mem_iff_of_iUnion_source_eq_univ`: a chart-local property holds on every chart
  of a family exactly when it holds on the charts of a subfamily whose sources cover the space.
* `TauCeti.nonempty_chartedSpace_of_forall_exists_mem_source`: a chart at every point gives an
  atlas.
* `TauCeti.nonempty_chartedSpace_of_isOpen`: the charts of an open subspace, together with charts
  at the points outside it, form an atlas of the whole space;
  `TauCeti.nonempty_chartedSpace_of_isOpen_of_homeomorph` allows the charts at the points outside
  it to take values in a homeomorphic model.
* `TauCeti.chartedSpaceOfOpenParametrizations`: the inverses of a covering family of open
  parametrizations form an atlas with a prescribed chart at each point.
* `ChartedSpace.perfectSpace`: a charted space over a space without isolated points has no
  isolated points.
* `ChartedSpace.finite_of_compactSpace`: a compact charted space over a discrete model space is
  finite.
* `ChartedSpace.firstCountableTopology`: a charted space over a first countable model space is
  first countable.
* `ChartedSpace.isEmpty_of_discreteTopology`: so a nonempty discrete space has no atlas modelled on
  such a space.
* `ChartedSpace.dense_compl_of_countable`: countable sets have dense complements in a charted
  space over a model space where they do.
* `ChartedSpace.exists_opens_mem_t2Space`: a charted space over a Hausdorff model space is locally
  Hausdorff.
* `ChartedSpace.secondCountable_of_lindelof`: a Lindelöf charted space over a second-countable
  model space is second countable.
* `ChartedSpace.small_of_lindelof`: a Lindelöf charted space over a `v`-small model space is
  `v`-small, so it has a homeomorphic copy `Shrink.{v} X` in `Type v`.
-/

public section

open Filter Topology

universe v

namespace TauCeti

variable {H H' X Y : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace X]
  [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y] {x : X}

/-- The inverse of the chart at `x` maps punctured neighbourhoods of `chartAt H x x` into
punctured neighbourhoods of `x`. -/
theorem tendsto_chartAt_symm_nhdsNE (x : X) :
    Tendsto (chartAt H x).symm (𝓝[≠] (chartAt H x x)) (𝓝[≠] x) :=
  (chartAt H x).tendsto_symm_nhdsNE (mem_chart_source H x)

/-- The chart at `x` maps punctured neighbourhoods of `x` into punctured neighbourhoods of
`chartAt H x x`. -/
theorem tendsto_chartAt_nhdsNE (x : X) :
    Tendsto (chartAt H x) (𝓝[≠] x) (𝓝[≠] (chartAt H x x)) :=
  (chartAt H x).tendsto_nhdsNE (mem_chart_source H x)

/-- Near `e x`, the representative of `k` in a chart `e` is its representative in the preferred
chart at `x`, composed with the transition map from `e` to that chart. -/
theorem comp_symm_eventuallyEq_comp_chartAt_symm_comp {α : Type*} (k : X → α)
    {e : OpenPartialHomeomorph X H} (hx : x ∈ e.source) :
    k ∘ e.symm =ᶠ[𝓝 (e x)] (k ∘ (chartAt H x).symm) ∘ (chartAt H x ∘ e.symm) := by
  filter_upwards [(e.tendsto_symm hx).eventually (chart_source_mem_nhds H x)] with z hz
  simp [(chartAt H x).left_inv hz]

/-- Near `chartAt H x x`, the representative of `k ∘ φ` is the representative of `k` composed with
the representative of `φ`. -/
theorem comp_comp_chartAt_symm_eventuallyEq {α : Type*} (k : Y → α) {φ : X → Y}
    (hφ : ContinuousAt φ x) :
    (k ∘ φ) ∘ (chartAt H x).symm =ᶠ[𝓝 (chartAt H x x)]
      (k ∘ (chartAt H' (φ x)).symm) ∘ fun z ↦ chartAt H' (φ x) (φ ((chartAt H x).symm z)) := by
  have hcont : Tendsto (fun z ↦ φ ((chartAt H x).symm z)) (𝓝 (chartAt H x x)) (𝓝 (φ x)) :=
    hφ.tendsto.comp ((chartAt H x).tendsto_symm (mem_chart_source H x))
  filter_upwards [hcont.eventually (chart_source_mem_nhds H' (φ x))] with z hz
  simp [(chartAt H' (φ x)).left_inv hz]

section T2

variable [T2Space X]

/-- In a Hausdorff charted space, finitely many distinct points `p i` have pairwise disjoint open
neighbourhoods `V i` inside the domains of the charts at them. -/
theorem exists_pairwise_disjoint_isOpen_subset_chartAt_source {ι : Type*} [Finite ι]
    {p : ι → X} (hinj : Function.Injective p) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ (chartAt H (p i)).source) ∧
      (∀ i, p i ∈ V i) ∧ Pairwise (Function.onFun Disjoint V) := by
  obtain ⟨U, hU, hUdisj⟩ := (Set.finite_range p).t2_separation
  refine ⟨fun i => U (p i) ∩ (chartAt H (p i)).source,
    fun i => (hU (p i)).2.inter (chartAt H (p i)).open_source, fun i => Set.inter_subset_right,
    fun i => ⟨(hU (p i)).1, mem_chart_source H (p i)⟩, fun i j hij => ?_⟩
  exact (hUdisj (Set.mem_range_self i) (Set.mem_range_self j) (hinj.ne hij)).mono
    Set.inter_subset_left Set.inter_subset_left

end T2

omit [ChartedSpace H X] in
/-- **Chart-local properties.** Let `Q` be a property of the charts of a family `A` that holds on a
chart of `A` as soon as every point of its source lies in the source of a chart of `A` with `Q`.
Then `Q` holds on every chart of `A` exactly when it holds on the charts of a subfamily of `A`
whose sources cover the space. -/
theorem forall_mem_iff_of_iUnion_source_eq_univ {A : Set (OpenPartialHomeomorph X H)}
    {Q : OpenPartialHomeomorph X H → Prop}
    (hQ : ∀ e' ∈ A, (∀ x ∈ e'.source, ∃ e ∈ A, x ∈ e.source ∧ Q e) → Q e') {ι : Sort*}
    {e : ι → OpenPartialHomeomorph X H} (he : ∀ i, e i ∈ A)
    (hcover : ⋃ i, (e i).source = Set.univ) :
    (∀ e' ∈ A, Q e') ↔ ∀ i, Q (e i) := by
  refine ⟨fun h i ↦ h _ (he i), fun h e' he' ↦ hQ e' he' fun x _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x)
  exact ⟨e i, he i, hi, h i⟩

omit [ChartedSpace H X] in
/-- **Charts at every point.** A space has an atlas modelled on `H` as soon as every point lies in
the source of some open partial homeomorphism to `H`: choosing one at each point gives the atlas
and the preferred charts. -/
theorem nonempty_chartedSpace_of_forall_exists_mem_source
    (h : ∀ x, ∃ e : OpenPartialHomeomorph X H, x ∈ e.source) :
    Nonempty (ChartedSpace H X) := by
  choose e he using h
  exact ⟨{
    atlas := Set.range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := Set.mem_range_self }⟩

omit [ChartedSpace H X] in
/-- **Charts from an open subspace.** A space has an atlas modelled on `H` as soon as an open
subspace `U` has one and every point outside `U` lies in the source of some open partial
homeomorphism to `H`: the charts of `U` extend along the inclusion of `U`. -/
theorem nonempty_chartedSpace_of_isOpen {U : Set X} (hU : IsOpen U) [ChartedSpace H U]
    (h : ∀ x ∉ U, ∃ e : OpenPartialHomeomorph X H, x ∈ e.source) :
    Nonempty (ChartedSpace H X) := by
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun x ↦ ?_
  by_cases hx : x ∈ U
  · have : Nonempty H := ⟨chartAt H (⟨x, hx⟩ : U) ⟨x, hx⟩⟩
    exact ⟨(chartAt H (⟨x, hx⟩ : U)).liftOpenEmbedding hU.isOpenEmbedding_subtypeVal,
      ⟨⟨x, hx⟩, mem_chart_source _ _, rfl⟩⟩
  · exact h x hx

omit [ChartedSpace H X] in
/-- **Charts from an open subspace, through a change of model.** As
`TauCeti.nonempty_chartedSpace_of_isOpen`, when the points outside `U` lie in the sources of open
partial homeomorphisms to a model `H'` homeomorphic to `H`, such as `ℝ` for the charts of a curve
on `EuclideanSpace ℝ (Fin 1)`. -/
theorem nonempty_chartedSpace_of_isOpen_of_homeomorph {H' : Type*} [TopologicalSpace H']
    (φ : H' ≃ₜ H) {U : Set X} (hU : IsOpen U) [ChartedSpace H U]
    (h : ∀ x ∉ U, ∃ e : OpenPartialHomeomorph X H', x ∈ e.source) :
    Nonempty (ChartedSpace H X) :=
  nonempty_chartedSpace_of_isOpen hU fun x hx ↦
    let ⟨e, he⟩ := h x hx
    ⟨e.trans φ.toOpenPartialHomeomorph, by simpa using he⟩

section OpenParametrizations

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] {ι : Sort*}

/-- The inverses of all supplied open parametrizations form the atlas. At `x`, the
preferred chart is the inverse of the parametrization selected by `iAt x`. -/
@[instance_reducible]
def chartedSpaceOfOpenParametrizations (F : ι → OpenPartialHomeomorph H M) (iAt : M → ι)
    (hcover : ∀ x, x ∈ (F (iAt x)).target) : ChartedSpace H M where
  atlas := Set.range fun i ↦ (F i).symm
  chartAt x := (F (iAt x)).symm
  mem_chart_source x := by simpa only [OpenPartialHomeomorph.symm_source] using hcover x
  chart_mem_atlas x := Set.mem_range_self (iAt x)

variable (F : ι → OpenPartialHomeomorph H M) (iAt : M → ι)
  (hcover : ∀ x, x ∈ (F (iAt x)).target)

/-- The constructed atlas contains the inverses of the full family of parametrizations. -/
@[simp]
theorem chartedSpaceOfOpenParametrizations_atlas :
    letI := chartedSpaceOfOpenParametrizations F iAt hcover
    atlas H M = Set.range fun i ↦ (F i).symm := (rfl)

/-- The preferred chart at a point is the inverse of its selected parametrization. -/
@[simp]
theorem chartedSpaceOfOpenParametrizations_chartAt (x : M) :
    letI := chartedSpaceOfOpenParametrizations F iAt hcover
    chartAt H x = (F (iAt x)).symm := (rfl)

/-- Atlas membership is equivalent to being the inverse of one of the parametrizations. -/
theorem mem_atlas_chartedSpaceOfOpenParametrizations_iff (e : OpenPartialHomeomorph M H) :
    letI := chartedSpaceOfOpenParametrizations F iAt hcover
    e ∈ atlas H M ↔ ∃ i, e = (F i).symm := by
  simp only [chartedSpaceOfOpenParametrizations_atlas, Set.mem_range, eq_comm]

/-- Each parametrization contributes its inverse to the constructed atlas. -/
theorem symm_mem_atlas_chartedSpaceOfOpenParametrizations (i : ι) :
    letI := chartedSpaceOfOpenParametrizations F iAt hcover
    (F i).symm ∈ atlas H M :=
  (mem_atlas_chartedSpaceOfOpenParametrizations_iff F iAt hcover _).mpr ⟨i, rfl⟩

end OpenParametrizations

end TauCeti

/-- A charted space over a space without isolated points has no isolated points: the chart at
`x` sends `x` to a point that is not isolated. -/
theorem ChartedSpace.perfectSpace {H X : Type*} [TopologicalSpace H] [PerfectSpace H]
    [TopologicalSpace X] [ChartedSpace H X] : PerfectSpace X :=
  perfectSpace_iff_forall_not_isolated.2 fun x ↦ (chartAt H x).nhdsNE_neBot (mem_chart_source H x)

/-- A compact charted space over a discrete model space is finite. In particular a compact manifold
of dimension `0` is finite. -/
theorem ChartedSpace.finite_of_compactSpace (H X : Type*) [TopologicalSpace H] [DiscreteTopology H]
    [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X] : Finite X :=
  have := ChartedSpace.discreteTopology H X
  finite_of_compact_of_discrete

/-- If the model space is locally connected and has no isolated points, every point of a charted
space has another point in its connected component. -/
theorem ChartedSpace.exists_ne_mem_connectedComponent (H : Type*) {X : Type*}
    [TopologicalSpace H] [LocallyConnectedSpace H] [PerfectSpace H]
    [TopologicalSpace X] [ChartedSpace H X] (x : X) :
    ∃ y ≠ x, y ∈ connectedComponent x := by
  have := ChartedSpace.perfectSpace (H := H) (X := X)
  have := ChartedSpace.locallyConnectedSpace H X
  have hx : connectedComponent x ∈ 𝓝 x :=
    isOpen_connectedComponent.mem_nhds mem_connectedComponent
  obtain ⟨y, hne, hconn⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {x}ᶜ hx)
  exact ⟨y, hne, hconn⟩

/-- A charted space over a first countable space is first countable: the neighbourhoods of `x` are
the images under the inverse of the chart at `x` of those of `chartAt H x x`. -/
theorem ChartedSpace.firstCountableTopology {H X : Type*} [TopologicalSpace H]
    [FirstCountableTopology H] [TopologicalSpace X] [ChartedSpace H X] :
    FirstCountableTopology X :=
  ⟨fun x ↦ by
    rw [← (chartAt H x).symm_map_nhds_eq (mem_chart_source H x)]
    infer_instance⟩

/-- Countable sets have dense complements in a charted space whose model space has this property,
such as a nontrivial real vector space (`Set.Countable.dense_compl`): a nonempty open set read in
a chart is a nonempty open set of the model space, so it is not covered by the image of a
countable set. -/
theorem ChartedSpace.dense_compl_of_countable {H X : Type*} [TopologicalSpace H]
    [TopologicalSpace X] [ChartedSpace H X] (hH : ∀ t : Set H, t.Countable → Dense tᶜ)
    {s : Set X} (hs : s.Countable) : Dense sᶜ := by
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ ↦ ?_
  set e := chartAt H x
  have hxe : x ∈ e.source := mem_chart_source H x
  obtain ⟨y, ⟨hyt, hyU⟩, hys⟩ := (hH _ (hs.image e)).inter_open_nonempty
    (e.target ∩ e.symm ⁻¹' U) (e.isOpen_inter_preimage_symm hU)
    ⟨e x, e.map_source hxe, by simpa [e.left_inv hxe] using hx⟩
  exact ⟨e.symm y, hyU, fun h ↦ hys ⟨e.symm y, h, e.right_inv hyt⟩⟩

/-- A nonempty discrete space has no atlas modelled on a space without isolated points: every point
of a charted space over such a space is a limit of other points (`ChartedSpace.perfectSpace`). -/
theorem ChartedSpace.isEmpty_of_discreteTopology (H X : Type*) [TopologicalSpace H]
    [PerfectSpace H] [TopologicalSpace X] [DiscreteTopology X] [Nonempty X] :
    IsEmpty (ChartedSpace H X) := by
  refine ⟨fun _ ↦ ?_⟩
  have := ChartedSpace.perfectSpace (H := H) (X := X)
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (PerfectSpace.not_isolated x).ne
    ((isOpen_singleton_iff_punctured_nhds x).1 (isOpen_discrete _))

/-- A charted space over a Hausdorff model space is locally Hausdorff: each point lies in an open
set, the source of its preferred chart, which is Hausdorff in the subspace topology. -/
theorem ChartedSpace.exists_opens_mem_t2Space (H : Type*) {X : Type*} [TopologicalSpace H]
    [T2Space H] [TopologicalSpace X] [ChartedSpace H X] (x : X) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ T2Space U :=
  ⟨⟨_, (chartAt H x).open_source⟩, mem_chart_source H x,
    (chartAt H x).toHomeomorphSourceTarget.isEmbedding.t2Space⟩

/-- A Lindelöf charted space over a second-countable model space is second countable. -/
theorem ChartedSpace.secondCountable_of_lindelof (H X : Type*) [TopologicalSpace H]
    [SecondCountableTopology H] [TopologicalSpace X] [ChartedSpace H X] [LindelofSpace X] :
    SecondCountableTopology X := by
  obtain ⟨s, hsc, hsU⟩ := LindelofSpace.elim_nhds_subcover (fun x : X ↦ (chartAt H x).source)
    fun x ↦ chart_source_mem_nhds H x
  exact ChartedSpace.secondCountable_of_countable_cover H hsU hsc

/-- A Lindelöf charted space over a `v`-small model space is `v`-small: countably many chart domains
cover it, and each chart domain injects into the model space. -/
theorem ChartedSpace.small_of_lindelof (H X : Type*) [TopologicalSpace H] [Small.{v} H]
    [TopologicalSpace X] [ChartedSpace H X] [LindelofSpace X] : Small.{v} X := by
  obtain ⟨s, hsc, hsU⟩ := LindelofSpace.elim_nhds_subcover (fun x : X ↦ (chartAt H x).source)
    fun x ↦ chart_source_mem_nhds H x
  have := hsc.to_subtype
  -- Read each point in a chart of the countable cover whose domain contains it.
  choose c hc hxc using fun x : X ↦
    Set.mem_iUnion₂.1 (hsU.symm ▸ Set.mem_univ x : x ∈ ⋃ y ∈ s, (chartAt H y).source)
  refine small_of_injective (f := fun x : X ↦ ((⟨c x, hc x⟩ : s), chartAt H (c x) x)) ?_
  intro x y hxy
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
  obtain ⟨h₁, h₂⟩ := hxy
  have hy := hxc y
  rw [← h₁] at hy h₂
  exact (chartAt H (c x)).injOn (hxc x) hy h₂
