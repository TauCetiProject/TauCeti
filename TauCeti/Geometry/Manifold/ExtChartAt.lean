/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Sets.Compacts
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Coordinate overlaps, measurability, precompact chart neighborhoods and transported charts

Mathlib's extended chart at a point is a `PartialEquiv` between a manifold and its model vector
space. Its restrictions to the chart source and target are mutually continuous, hence the chart
restricted to its source is a measurable embedding for Borel measurable spaces. This is the
form used to transport measures between a manifold and coordinates. Conversely, a subset of a
chart source is measurable exactly when its coordinate image is.

Before choosing a measurable structure on the manifold, chart measurability expresses
measurability in each preferred chart. When the chart space `H` is locally compact, compact sets
admit finite open chart covers whose coordinate images lie in compact subsets of the chart targets,
even without Hausdorffness. On a sigma-compact Hausdorff manifold these compact coordinate sets
can instead be chosen to give a locally finite cover of the whole manifold.

The extended chart of a product manifold has the product of the targets of the factor charts as
its target (`TauCeti.extChartAt_prod_target`), and it and its inverse act componentwise
(`TauCeti.extChartAt_prod_apply`, `TauCeti.extChartAt_prod_symm_apply`). The intrinsic chart
source `TauCeti.chartSource` at a point is an open subset of the manifold; a product of such
sources lies in the source of the extended product chart. On a product `M × E'` with a normed
space `E'`, the extended chart is the chart of `M` on the first factor and the identity on `E'`
(`TauCeti.extChartAt_prod_modelSpace_apply`, `TauCeti.extChartAt_prod_modelSpace_symm_apply`).
Consequently, the slices of a coordinate expression of a function on `M × 𝕜` are the slices of the
function itself, read in the chart of `M` (`TauCeti.comp_extChartAt_symm_prodMk_left`,
`TauCeti.comp_extChartAt_symm_prodMk_right`), and local independence of the last coordinate
passes to coordinate expressions (`TauCeti.eventually_comp_extChartAt_symm_eq`).

Coordinate changes transport images of subsets of chart overlaps and are injective there,
without differentiability assumptions, and they take values in the range of the model; for a
boundaryless model, their domains are open. A compact coordinate set of a chart is covered by
finitely many compact pieces, each in the overlap with one of a given family of charts at points of
the manifold. On an open subset, extended chart targets lie in the ambient chart targets, and
inverse charts agree through inclusion on the smaller target; on an open subset of a normed space
all charts coincide and the inverse charts fix the points of the subset. Near a chart point the
inverse charts of nested open subsets likewise differ only by the inclusion. Over `ℝ`, every chart
point has a convex neighbourhood within the model range, inside the chart target, on which flat
calculus applies even when the manifold has boundary.

For a boundaryless model `I`, a chart `c` read in the model vector space and then moved by a
homeomorphism `Ψ` is again a chart, `OpenPartialHomeomorph.extendTrans`. When the charts lie in the
maximal atlas and `Ψ` is smooth with smooth inverse, the transition maps between such charts are
smooth; such charts are recorded by `OpenPartialHomeomorph.IsExtendTransChart`.

## Main results

* `IsLocalMin.comp_extChartAt_symm`, `IsLocalMax.comp_extChartAt_symm` and
  `IsLocalExtr.comp_extChartAt_symm`: local extrema pass to the preferred coordinate expression.

* `TauCeti.extChartAt_prod_modelSpace_apply` and `TauCeti.extChartAt_prod_modelSpace_symm_apply`:
  the extended chart of `M × E'` for a normed space `E'` is the identity on `E'`.
* `TauCeti.comp_extChartAt_symm_prodMk_left`, `TauCeti.comp_extChartAt_symm_prodMk_right` and
  `TauCeti.eventually_comp_extChartAt_symm_eq`: slices of coordinate expressions on `M × 𝕜`.
* `TauCeti.extChartAt_model_symm_eq_chartAt_symm`,
  `TauCeti.extChartAt_model_apply_eq_chartAt_apply`: on a manifold modelled on its model space, the
  preferred extended chart is the preferred chart.
* `TauCeti.comp_extChartAt_symm_comp_extChartAt_eventuallyEq`: a chart representative
  composed with its chart agrees locally with the original function.
* `ModelWithCorners.tendsto_extChartAt_nhdsNE`, `ModelWithCorners.tendsto_extChartAt_symm_nhdsNE`:
  punctured neighbourhoods at a point and at its extended chart image map into one another (the
  inverse direction for a boundaryless model).
* `TauCeti.measurableEmbedding_extChartAt_restrict`: an extended chart restricted to its source is
  a measurable embedding.
* `MeasurableSet.image_extChartAt`: for a Borel measurable space on the manifold, the image of a
  measurable subset of a chart source is measurable in the model space, for any measurable space
  on the model space in which open sets are measurable.
* `TauCeti.measurableSet_image_extChartAt_iff`: for Borel measurable spaces on the manifold and
  the model space, a subset of a chart source is measurable exactly when its image in the model
  space is.
* `ContinuousOn.extend_comp_extend_symm`: the coordinate expression of a map continuous on a set
  is continuous on its domain, for extended charts over any models.
* `TauCeti.locallyCompactSpace_extChartAt_target`: over a locally compact model, every extended
  chart target is locally compact.
* `CompleteSpace.of_locallyCompact_manifold`: a nonempty locally compact manifold is modelled on a
  complete space.
* `TauCeti.exists_countable_chartExhaustion`: a sigma-compact manifold with locally compact model
  is covered by the sources of countably many charts, whose targets have compact exhaustions.
* `TauCeti.IsChartMeasurable`: chartwise measurability without a measurable structure on the
  manifold.
* `TauCeti.IsChartMeasurable.measurableSet_inter_preimage`: measurable parameter pieces for maps
  continuous only on their measurable domain.
* `TauCeti.exists_open_extChartAt_overlap`: an open neighborhood in the model space carrying an
  overlap between two inherited extended charts under `ModelWithCorners.extendCoordChange`.
* `TauCeti.isOpen_setOf_extChartAt_symm_mem`: openness in an inherited chart target of the points
  represented in a relatively open subset of another inherited chart target.
* `TauCeti.exists_finite_precompact_chart_cover` and
  `TauCeti.exists_finite_precompact_chart_cover_of_isOpen_cover`: finite open chart covers (and
  refinements of open covers) with compact coordinate bounds for compact subsets of manifolds
  modelled on a locally compact space.
* `TauCeti.exists_finite_compact_chart_cover` and
  `TauCeti.exists_finite_compact_chart_cover_of_opens_cover`: a compact manifold modelled on a
  locally compact space is covered by the relative interiors of finitely many compact coordinate
  sets, subordinate to any given open cover.
* `TauCeti.CompactChartAtlas`: a finite family of compact coordinate sets whose relative interiors
  cover `M`; `TauCeti.CompactChartAtlas.instNonempty` provides one on a compact manifold modelled
  on a locally compact space.
* `TauCeti.exists_locallyFinite_compact_extChartAt_cover`: a locally finite compact coordinate
  cover of a locally compact, sigma-compact Hausdorff manifold.
* `Topology.IsInducing.exists_isOpen_extChartAt_zero_mem`: along an inducing map out of a
  manifold, an open set cutting the source of the chart at `x₀` down to points whose chart image
  stays in a given neighbourhood of the chart point;
  `Topology.IsInducing.exists_isOpen_nhds_mapsTo_extChartAt_mem_source` is its version for a
  parameter factor and a partial homeomorphism on the parametric chart.
* `TauCeti.exists_ball_inter_range_subset_extChartAt`: a small ball about the chart point,
  intersected with the model range, lies in the chart target and over a given neighbourhood;
  `TauCeti.convex_uniqueDiffOn_ball_inter_range_extChartAt`: such a set is convex, has unique
  derivatives and contains the chart point.
* `TauCeti.exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt`: a convex neighbourhood of the
  chart point within the model range, inside the chart target, with unique derivatives and
  interior accumulating at the chart point;
  `TauCeti.exists_convex_subset_mem_nhdsWithin_extChartAt_target` gives a convex neighbourhood
  within the target of any point of a chart target.
* `TauCeti.exists_contDiffBump_extChartAt_subset`: on a boundaryless manifold, a bump function in
  the chart at a point of an open set `U`, with closed outer ball in the chart target and image
  in `U`; `TauCeti.isCompact_extChartAt_symm_image_closedBall` shows such images are compact.
* `OpenPartialHomeomorph.extendTrans` and `OpenPartialHomeomorph.contDiffOn_extendTrans_comp_symm`:
  charts read in the model vector space and moved by a homeomorphism, and their smooth transition
  maps; `OpenPartialHomeomorph.coe_extendTrans` and
  `OpenPartialHomeomorph.toPartialEquiv_extendTrans_refl` relate them to
  `OpenPartialHomeomorph.extend`.
* `OpenPartialHomeomorph.IsExtendTransChart`, with its characterisation
  `OpenPartialHomeomorph.isExtendTransChart_iff`, its intro lemma
  `OpenPartialHomeomorph.isExtendTransChart_extendTrans` and its smooth transition maps
  `OpenPartialHomeomorph.IsExtendTransChart.contDiffOn_comp_symm`.
* `OpenPartialHomeomorph.extend_modelWithCornersSelf`,
  `OpenPartialHomeomorph.isOpen_extend_target_inter_preimage`,
  `OpenPartialHomeomorph.mem_interior_extend_target_inter_preimage`, and
  `OpenPartialHomeomorph.continuousOn_extend_comp_symm`: topological properties of extended
  charts and coordinate expressions.
-/

public section

open scoped Manifold Topology

universe u

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- A local minimum remains a local minimum in the preferred extended chart. -/
theorem _root_.IsLocalMin.comp_extChartAt_symm {α : Type*} [Preorder α] {f : M → α} {x : M}
    (h : IsLocalMin f x) :
    IsLocalMin (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have hm : IsLocalMin f ((extChartAt I x).symm (extChartAt I x x)) := by
    rwa [extChartAt_to_inv]
  exact hm.comp_continuous (continuousAt_extChartAt_symm x)

/-- A local maximum remains a local maximum in the preferred extended chart. -/
theorem _root_.IsLocalMax.comp_extChartAt_symm {α : Type*} [Preorder α] {f : M → α} {x : M}
    (h : IsLocalMax f x) :
    IsLocalMax (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  IsLocalMin.comp_extChartAt_symm (α := αᵒᵈ) h

/-- A local extremum remains a local extremum in the preferred extended chart. -/
theorem _root_.IsLocalExtr.comp_extChartAt_symm {α : Type*} [Preorder α] {f : M → α} {x : M}
    (h : IsLocalExtr f x) :
    IsLocalExtr (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  h.elim (fun hm ↦ Or.inl (hm.comp_extChartAt_symm (I := I)))
    (fun hm ↦ Or.inr (hm.comp_extChartAt_symm (I := I)))

/-- The target of the extended chart of a product manifold at `x` is the product of the targets
of the extended charts of the factors at the components of `x`. -/
theorem extChartAt_prod_target {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (x : M × M') :
    (extChartAt (I.prod I') x).target =
      (extChartAt I x.1).target ×ˢ (extChartAt I' x.2).target := by
  rw [extChartAt_prod, PartialEquiv.prod_target]

section ProdChart

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The extended chart of a product manifold acts componentwise. -/
theorem extChartAt_prod_apply (x y : M × M') :
    extChartAt (I.prod I') x y = (extChartAt I x.1 y.1, extChartAt I' x.2 y.2) := by
  rw [extChartAt_prod, PartialEquiv.prod_coe]

/-- The inverse extended chart of a product manifold acts componentwise. -/
theorem extChartAt_prod_symm_apply (x : M × M') (z : E × E') :
    (extChartAt (I.prod I') x).symm z =
      ((extChartAt I x.1).symm z.1, (extChartAt I' x.2).symm z.2) := by
  rw [extChartAt_prod, PartialEquiv.prod_coe_symm]

/-- The source of the preferred chart at `x`, as an open subset of the manifold. -/
abbrev chartSource (x : M) : TopologicalSpace.Opens M :=
  ⟨(chartAt H x).source, (chartAt H x).open_source⟩

/-- A pair of points of the chart sources at the components of `x` lies in the source of the
extended product chart at `x`. -/
theorem mem_extChartAt_prod_source (x : M × M')
    (r : chartSource (H := H) x.1 × chartSource (H := H') x.2) :
    ((r.1 : M), (r.2 : M')) ∈ (extChartAt (I.prod I') x).source := by
  rw [extChartAt_prod, PartialEquiv.prod_source, extChartAt_source, extChartAt_source]
  exact ⟨r.1.property, r.2.property⟩

/-- The centre of the product of the chart sources at the components of `x`. -/
abbrev chartSourceCentre (x : M × M') : chartSource (H := H) x.1 × chartSource (H := H') x.2 :=
  (⟨x.1, mem_chart_source H x.1⟩, ⟨x.2, mem_chart_source H' x.2⟩)

/-- The product of the chart sources at the components of `x` is the whole source of its
extended product chart at the centre. -/
theorem mem_extChartAt_chartSourceCentre_source (x : M × M')
    (r : chartSource (H := H) x.1 × chartSource (H := H') x.2) :
    r ∈ (extChartAt (I.prod I') (chartSourceCentre x)).source := by
  rw [extChartAt_prod, PartialEquiv.prod_source, extChartAt_source, extChartAt_source]
  simp only [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source,
    Set.mem_prod, Set.mem_preimage]
  exact ⟨r.1.property, r.2.property⟩

end ProdChart

/-- On a product `M × E'` with a normed space `E'`, the extended chart at `x` is the extended
chart of `M` at `x.1` on the first factor and the identity on `E'`. This is not a `simp` lemma:
`simp` unfolds `extChartAt` on the left-hand side before this lemma could fire. -/
theorem extChartAt_prod_modelSpace_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    (x y : M × E') : extChartAt (I.prod 𝓘(𝕜, E')) x y = (extChartAt I x.1 y.1, y.2) := by
  simp only [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq]

/-- On a product `M × E'` with a normed space `E'`, the inverse of the extended chart at `x` is the
inverse of the extended chart of `M` at `x.1` on the first factor and the identity on `E'`. -/
theorem extChartAt_prod_modelSpace_symm_apply {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] (x : M × E') (u : E × E') :
    (extChartAt (I.prod 𝓘(𝕜, E')) x).symm u = ((extChartAt I x.1).symm u.1, u.2) := by
  simp only [extChartAt_prod, PartialEquiv.prod_coe_symm, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]

/-- The slice of the coordinate expression of `f : M × 𝕜 → α` in the preferred chart at `z`
through the chart image of a point `x` of the chart source is the slice of `f` through `x`. -/
theorem comp_extChartAt_symm_prodMk_left {α : Type*} {f : M × 𝕜 → α} (z : M × 𝕜) {x : M}
    (hx : x ∈ (extChartAt I z.1).source) :
    (fun s ↦ (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z).symm) ((extChartAt I z.1 x, s))) =
      fun s ↦ f (x, s) := by
  funext s
  simp only [Function.comp_apply, extChartAt_prod_modelSpace_symm_apply,
    (extChartAt I z.1).left_inv hx]

/-- The slice of the coordinate expression of `f : M × 𝕜 → α` in the preferred chart at `z` at a
fixed last coordinate `s` is the coordinate expression of the slice of `f` at `s`. -/
theorem comp_extChartAt_symm_prodMk_right {α : Type*} {f : M × 𝕜 → α} (z : M × 𝕜) (s : 𝕜) :
    (fun v ↦ (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z).symm) (v, s)) =
      (fun x ↦ f (x, s)) ∘ (extChartAt I z.1).symm := by
  funext v
  simp only [Function.comp_apply, extChartAt_prod_modelSpace_symm_apply]

/-- A function on `M × 𝕜` independent of the last coordinate near `(p, t₀)` has a coordinate
expression in the preferred chart at `(p, t₀)` independent of the last coordinate near the chart
image of `(p, t₀)`. -/
theorem eventually_comp_extChartAt_symm_eq {α : Type*} {f : M × 𝕜 → α} {p : M} {t₀ : 𝕜}
    (hf : ∀ᶠ z in 𝓝 (p, t₀), f z = f (z.1, t₀)) :
    ∀ᶠ w in 𝓝 (extChartAt I p p, t₀),
      (f ∘ (extChartAt (I.prod 𝓘(𝕜)) (p, t₀)).symm) w =
        (f ∘ (extChartAt (I.prod 𝓘(𝕜)) (p, t₀)).symm) (w.1, t₀) := by
  have ht : Filter.Tendsto (extChartAt (I.prod 𝓘(𝕜)) (p, t₀)).symm (𝓝 (extChartAt I p p, t₀))
      (𝓝 (p, t₀)) := by
    have hc := (continuousAt_extChartAt_symm (I := I.prod 𝓘(𝕜)) (p, t₀)).tendsto
    rwa [extChartAt_to_inv, extChartAt_prod_modelSpace_apply] at hc
  filter_upwards [ht.eventually hf] with w hw
  simp only [Function.comp_apply, extChartAt_prod_modelSpace_symm_apply] at hw ⊢
  exact hw

/-- Near the center of an extended chart, composing a chart representative with the chart
recovers the original function. No continuity of the function is needed. -/
theorem comp_extChartAt_symm_comp_extChartAt_eventuallyEq {α : Type*} (f : M → α) (x : M) :
    (f ∘ (extChartAt I x).symm) ∘ extChartAt I x =ᶠ[𝓝 x] f := by
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  exact congrArg f ((extChartAt I x).left_inv hy)

/-- The inverse of the extended chart at `x` sends a point of its target into the source of the
chart at `x`. -/
theorem extChartAt_symm_mem_chart_source {x : M} {z : E} (hz : z ∈ (extChartAt I x).target) :
    (extChartAt I x).symm z ∈ (chartAt H x).source := by
  simpa only [extChartAt_source] using (extChartAt I x).map_target hz

variable (I) in
/-- The extended chart at `x` maps punctured neighbourhoods of `x` into punctured neighbourhoods of
`extChartAt I x x`. -/
theorem _root_.ModelWithCorners.tendsto_extChartAt_nhdsNE (x : M) :
    Filter.Tendsto (extChartAt I x) (𝓝[≠] x) (𝓝[≠] (extChartAt I x x)) :=
  (I.continuous.continuousAt.tendsto_nhdsNE I.injective).comp (tendsto_chartAt_nhdsNE x)

variable (I) in
/-- For a boundaryless model, the inverse of the extended chart at `x` maps punctured
neighbourhoods of `extChartAt I x x` into punctured neighbourhoods of `x`. -/
theorem _root_.ModelWithCorners.tendsto_extChartAt_symm_nhdsNE [I.Boundaryless] (x : M) :
    Filter.Tendsto (extChartAt I x).symm (𝓝[≠] (extChartAt I x x)) (𝓝[≠] x) := by
  have hI : Filter.Tendsto I.symm (𝓝[≠] (extChartAt I x x)) (𝓝[≠] (chartAt H x x)) := by
    have h := (I.toHomeomorph.symm.map_punctured_nhds_eq (I.toHomeomorph (chartAt H x x))).le
    rwa [Homeomorph.symm_apply_apply, ModelWithCorners.toHomeomorph_apply] at h
  exact (tendsto_chartAt_symm_nhdsNE x).comp hI

/-- A point `y` of the closure of `s` is read in its preferred extended chart as a point of the
closure of the chart image of `s`, intersected with the range of the model. -/
theorem extChartAt_mem_closure_preimage_symm_inter_range {s : Set M} {y : M}
    (hy : y ∈ closure s) :
    extChartAt I y y ∈ closure ((extChartAt I y).symm ⁻¹' s ∩ Set.range I) := by
  rw [mem_closure_iff_nhdsWithin_neBot] at hy ⊢
  rw [← map_extChartAt_nhdsWithin]
  exact hy.map _

variable (I) in
/-- Every value of an extended chart lies in the range of the model with corners. -/
theorem Manifold.extChartAt_mem_range (x y : M) : extChartAt I x y ∈ Set.range I := ⟨_, rfl⟩

/-- A point of the chart source at `x` whose chart image lies in `s` lies in the extended chart
source, and its chart image lies in `s ∩ range I`. -/
theorem mem_extChartAt_source_and_mem_of_mem_preimage {x y : M} {s : Set E}
    (hy : y ∈ (chartAt H x).source ∩ extChartAt I x ⁻¹' s) :
    y ∈ (extChartAt I x).source ∧ extChartAt I x y ∈ s ∩ Set.range I :=
  ⟨by simpa only [extChartAt_source] using hy.1, hy.2, Manifold.extChartAt_mem_range I x y⟩

/-- Changing extended coordinates transports the coordinate image of a subset of the overlap
onto its image in the second chart. No differentiability assumption is needed. -/
theorem extChartAt_coordChange_image (α β : M) {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source ∩ (extChartAt I β).source) :
    ((extChartAt I α).symm ≫ extChartAt I β) '' ((extChartAt I α) '' s) =
      (extChartAt I β) '' s := by
  simp only [Set.image_image]
  apply Set.image_congr
  intro x hx
  exact congrArg (extChartAt I β) ((extChartAt I α).left_inv (hsub hx).1)

/-- Extended coordinate changes are injective on the coordinate image of any subset of the
chart overlap. No differentiability assumption is needed. -/
theorem injOn_extChartAt_coordChange (α β : M) {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source ∩ (extChartAt I β).source) :
    Set.InjOn ((extChartAt I α).symm ≫ extChartAt I β) ((extChartAt I α) '' s) := by
  apply ((extChartAt I α).symm ≫ extChartAt I β).injOn.mono
  rintro _ ⟨x, hx, rfl⟩
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source, Set.mem_inter_iff,
    Set.mem_preimage, (extChartAt I α).left_inv (hsub hx).1]
  exact ⟨(extChartAt I α).map_source (hsub hx).1, (hsub hx).2⟩

variable (I) in
/-- A change of extended charts takes values in the range of the model. -/
theorem mapsTo_extChartAt_comp_extChartAt_symm (j k : M) (s : Set E) :
    Set.MapsTo (extChartAt I j ∘ (extChartAt I k).symm) s (Set.range I) :=
  fun y _ ↦ Manifold.extChartAt_mem_range I j ((extChartAt I k).symm y)

omit [ChartedSpace H M] in
/-- For a boundaryless model, the domain of the change of coordinates between two charts is
open. -/
theorem _root_.ModelWithCorners.isOpen_extendCoordChange_source [I.Boundaryless]
    {e e' : OpenPartialHomeomorph M H} : IsOpen (I.extendCoordChange e e').source :=
  (e.continuousOn_extend_symm (I := I)).isOpen_inter_preimage e.isOpen_extend_target
    e'.isOpen_extend_source

omit [ChartedSpace H M] in
/-- For a boundaryless model, the coordinate overlap is a neighborhood of the coordinate of
any point in both chart domains. -/
theorem _root_.ModelWithCorners.extendCoordChange_source_mem_nhds [I.Boundaryless]
    {e e' : OpenPartialHomeomorph M H} {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    (I.extendCoordChange e e').source ∈ 𝓝 (I (e x)) := by
  apply I.isOpen_extendCoordChange_source.mem_nhds
  rw [← OpenPartialHomeomorph.extend_image_source_inter]
  exact Set.mem_image_of_mem _ ⟨hx, hx'⟩

omit [ChartedSpace H M] in
/-- A change of extended charts sends the coordinate of a point in the first chart to its
coordinate in the second chart. -/
@[simp]
theorem _root_.ModelWithCorners.extendCoordChange_apply {e e' : OpenPartialHomeomorph M H}
    {x : M} (hx : x ∈ e.source) :
    I.extendCoordChange e e' (I (e x)) = I (e' x) := by
  simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    Function.comp_apply, I.left_inv, e.left_inv hx]

/-- On preferred charts, `ModelWithCorners.extendCoordChange` evaluates as the inverse of the first
extended chart followed by the second extended chart. -/
theorem _root_.ModelWithCorners.extendCoordChange_chartAt_apply (x₁ x₂ : M) (z : E) :
    I.extendCoordChange (chartAt H x₁) (chartAt H x₂) z =
      extChartAt I x₂ ((extChartAt I x₁).symm z) := by
  simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply, extChartAt]

omit [ChartedSpace H M] in
/-- Near a point in a chart overlap, changing coordinates and then applying the inverse of the
second extended chart agrees with the inverse of the first extended chart. -/
theorem _root_.ModelWithCorners.extend_symm_comp_extendCoordChange_eventuallyEq
    {e e' : OpenPartialHomeomorph M H} {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    (e'.extend I).symm ∘ I.extendCoordChange e e' =ᶠ[𝓝 (I (e x))] (e.extend I).symm := by
  filter_upwards [e.extend_preimage_mem_nhds (I := I) hx (e'.open_source.mem_nhds hx')] with y hy
  exact (e'.extend I).left_inv (by rw [e'.extend_source]; exact hy)

end TauCeti

namespace TopologicalSpace.Opens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A point of an open subset lies in its inherited extended chart source if and only if its
ambient point lies in the ambient extended chart source. -/
theorem extChartAt_source_eq (U : Opens M) (x y : U) :
    y ∈ (extChartAt I x).source ↔ (y : M) ∈ (extChartAt I (x : M)).source := by
  simp only [extChartAt_source, chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source,
    Set.mem_preimage]

/-- An inherited extended chart evaluates to the ambient extended chart at the underlying point. -/
theorem extChartAt_apply (U : Opens M) (x y : U) :
    extChartAt I x y = extChartAt I (x : M) (y : M) := by
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply, chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]

/-- An inherited extended chart restricts the ambient target to the points whose inverse
coordinates lie in the open subset. -/
theorem extChartAt_target_eq (U : Opens M) (x : U) :
    (extChartAt I x).target = (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (U : Set M) := by
  ext z
  simp [extChartAt, chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def,
    PartialEquiv.trans_target, Function.comp_def, and_assoc]

/-- The target of an inherited extended chart is contained in the ambient chart target. -/
theorem extChartAt_target_subset (U : Opens M) (x : U) :
    (extChartAt I x).target ⊆ (extChartAt I (x : M)).target := by
  intro z hz
  simp only [extChartAt, OpenPartialHomeomorph.extend_target] at hz ⊢
  exact ⟨(chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hz.1, hz.2⟩

/-- On the inherited chart target, the inverse extended chart followed by inclusion is the
ambient inverse extended chart. -/
theorem coe_extChartAt_symm_apply (U : Opens M) (x : U) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    ((extChartAt I x).symm z : M) = (extChartAt I (x : M)).symm z := by
  simp only [extChartAt, OpenPartialHomeomorph.extend_target] at hz
  simpa only [extChartAt, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
    chartAt_eq] using (chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hz.1

/-- On the target of an inherited extended chart at `x₁ : U₁`, the ambient coordinate change to
the chart at `x₂ : U₂` computes the coordinates in `extChartAt I x₂` whenever the represented
point lies in `U₂`. -/
theorem extendCoordChange_chartAt_coe_apply {U₁ U₂ : Opens M} (x₁ : U₁) (x₂ : U₂)
    {z : E} (hz : z ∈ (extChartAt I x₁).target) {hy₂ : ((extChartAt I x₁).symm z : M) ∈ U₂} :
    I.extendCoordChange (chartAt H (x₁ : M)) (chartAt H (x₂ : M)) z =
      extChartAt I x₂ (⟨((extChartAt I x₁).symm z : M), hy₂⟩ : U₂) := by
  rw [I.extendCoordChange_chartAt_apply, ← U₁.coe_extChartAt_symm_apply x₁ hz,
    U₂.extChartAt_apply x₂]

end TopologicalSpace.Opens

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

open Set in
omit [ChartedSpace H M] in
/-- A compact coordinate set of a chart `e` is covered by finitely many compact pieces, each in
the overlap of `e` with the chart `σ x` at some point `x`. -/
theorem exists_finite_cover_extendCoordChange_source
    (σ : M → OpenPartialHomeomorph M H) (hσ : ∀ x, x ∈ (σ x).source)
    (e : OpenPartialHomeomorph M H) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (e.extend I).target) :
    ∃ (N : ℕ) (p : Fin N → M) (P : Fin N → Set E), (∀ j, IsCompact (P j)) ∧ (∀ j, P j ⊆ K) ∧
      (∀ j, P j ⊆ (I.extendCoordChange e (σ (p j))).source) ∧ K ⊆ ⋃ j, P j := by
  classical
  -- Each point of `K` has an open neighbourhood whose trace on `K` lies in a chart overlap.
  have hnhds (z : K) : (I.extendCoordChange e (σ ((e.extend I).symm z))).source ∈ 𝓝[K] (z : E) := by
    refine nhdsWithin_mono _ (hKt.trans (e.extend_target_subset_range (I := I)))
      (I.extendCoordChange_source_mem_nhdsWithin ?_)
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, (σ _).extend_source]
    exact ⟨hKt z.property, hσ _⟩
  choose u hu hzu huK using fun z : K ↦ mem_nhdsWithin.mp (hnhds z)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover u hu fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzu _⟩
  obtain ⟨Q, hQc, hQu, hKQ⟩ := hK.finite_compact_cover t u (fun z _ ↦ hu z)
    (by simpa only [iUnion_subtype] using ht)
  have hQK (z : K) (hz : z ∈ t) : Q z ⊆ K := hKQ ▸ subset_biUnion_of_mem (u := Q) hz
  refine ⟨t.card, fun j ↦ (e.extend I).symm (t.equivFin.symm j).val,
    fun j ↦ Q (t.equivFin.symm j), fun j ↦ hQc _, fun j ↦ hQK _ (t.equivFin.symm j).property,
    fun j w hw ↦ huK _ ⟨hQu _ hw, hQK _ (t.equivFin.symm j).property hw⟩, fun z hz ↦ ?_⟩
  rw [hKQ] at hz
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion.mpr ⟨t.equivFin ⟨y, hy⟩, by simpa using hzy⟩

/-- Given inherited extended charts at `x₁ : U₁` and `x₂ : U₂` and a subset `P` of
`(extChartAt I x₁).target` whose inverse-chart images lie in `U₂` and in the chart source at `x₂`,
there is an open set `W` in the model space such that `(extChartAt I x₁).target ∩ W` contains `P`
and maps into `(extChartAt I x₂).target` under the ambient coordinate change. -/
theorem exists_open_extChartAt_overlap {U₁ U₂ : TopologicalSpace.Opens M} (x₁ : U₁) (x₂ : U₂)
    {P : Set (extChartAt I x₁).target}
    (hoverlap : ∀ z ∈ P, ∃ hy₂ : ((extChartAt I x₁).symm z : M) ∈ U₂,
      (⟨((extChartAt I x₁).symm z : M), hy₂⟩ : U₂) ∈ (extChartAt I x₂).source) :
    ∃ W : Set E, IsOpen W ∧
      Subtype.val '' P ⊆ (extChartAt I x₁).target ∩ W ∧
      (∀ z ∈ (extChartAt I x₁).target ∩ W,
        (extChartAt I (x₁ : M)).symm z ∈ (U₂ : Set M) ∩ (extChartAt I (x₂ : M)).source) ∧
      (extChartAt I x₁).target ∩ W ⊆
        (I.extendCoordChange (chartAt H (x₁ : M)) (chartAt H (x₂ : M))).source ∧
      Set.MapsTo (I.extendCoordChange (chartAt H (x₁ : M)) (chartAt H (x₂ : M)))
        ((extChartAt I x₁).target ∩ W) (extChartAt I x₂).target := by
  let V₂ : Set M := (U₂ : Set M) ∩ (extChartAt I (x₂ : M)).source
  have hV₂ : IsOpen V₂ := U₂.isOpen.inter (isOpen_extChartAt_source (x₂ : M))
  have hsymm : Continuous (fun z : (extChartAt I x₁).target ↦ (extChartAt I (x₁ : M)).symm z) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_extChartAt_symm (x₁ : M)).mono (U₁.extChartAt_target_subset x₁))
  obtain ⟨W, hW, hOW⟩ := isOpen_induced_iff.mp (hV₂.preimage hsymm)
  have hmemS {z : E} (hz : z ∈ (extChartAt I x₁).target ∩ W) :
      (extChartAt I (x₁ : M)).symm z ∈ V₂ := by
    have hz' : (⟨z, hz.1⟩ : (extChartAt I x₁).target) ∈ Subtype.val ⁻¹' W := hz.2
    rwa [hOW] at hz'
  refine ⟨W, hW, ?_, fun _ hz ↦ hmemS hz, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨z, hzP, rfl⟩
    obtain ⟨hy₂, hy⟩ := hoverlap z hzP
    have hysrc : ((extChartAt I x₁).symm z : M) ∈ (extChartAt I (x₂ : M)).source :=
      (U₂.extChartAt_source_eq x₂ _).mp hy
    have hzV₂ : (extChartAt I (x₁ : M)).symm z ∈ V₂ := by
      rw [← U₁.coe_extChartAt_symm_apply x₁ z.property]
      exact ⟨hy₂, hysrc⟩
    have hzW : z ∈ Subtype.val ⁻¹' W := by
      rw [hOW]
      exact hzV₂
    exact ⟨z.property, hzW⟩
  · rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨U₁.extChartAt_target_subset x₁ hz.1, (hmemS hz).2⟩
  · rw [U₂.extChartAt_target_eq x₂]
    have hsrc := (hmemS hz).2
    refine ⟨(extChartAt I (x₂ : M)).map_source hsrc, ?_⟩
    rw [Set.mem_preimage, I.extendCoordChange_chartAt_apply,
      (extChartAt I (x₂ : M)).left_inv hsrc]
    exact (hmemS hz).1

/-- The extended chart of an open subset at a point sends that point to the same coordinates as
the extended chart of a larger open subset at its image under the inclusion. -/
theorem extChartAt_inclusion_self {U V : TopologicalSpace.Opens M} (h : U ≤ V) (x : U) :
    extChartAt I (TopologicalSpace.Opens.inclusion h x) (TopologicalSpace.Opens.inclusion h x) =
      extChartAt I x x := by
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]

/-- Near the chart image of a point of an open subset, the inverse extended chart of a larger
open subset is the inclusion composed with the inverse extended chart of the smaller one. -/
theorem extChartAt_inclusion_symm_eventuallyEq {U V : TopologicalSpace.Opens M} (h : U ≤ V)
    (x : U) :
    (extChartAt I (TopologicalSpace.Opens.inclusion h x)).symm =ᶠ[nhds (extChartAt I x x)]
      TopologicalSpace.Opens.inclusion h ∘ (extChartAt I x).symm := by
  have hc : Filter.Tendsto I.symm (nhds (extChartAt I x x))
      (nhds (chartAt H (TopologicalSpace.Opens.inclusion h x) (Set.inclusion h x))) := by
    simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using
      I.continuous_symm.tendsto (extChartAt I x x)
  exact (TopologicalSpace.Opens.chartAt_inclusion_symm_eventuallyEq h).comp_tendsto hc

open Set in
/-- **Shrinking along an embedding.** For an inducing map `ι : M → X` and an open set
`V ⊆ E × E` containing `(φ x₀, 0)`, with `φ` the extended chart at `x₀`, there is an open
`O ∋ ι x₀` such that a point `z` with `ι z ∈ O` lies in the source of `φ` with `(φ z, 0) ∈ V`. -/
theorem _root_.Topology.IsInducing.exists_isOpen_extChartAt_zero_mem {X : Type*}
    [TopologicalSpace X] {ι : M → X} (hι : Topology.IsInducing ι) {V : Set (E × E)}
    (hV : IsOpen V) {x₀ : M} (hx₀ : (extChartAt I x₀ x₀, (0 : E)) ∈ V) :
    ∃ O : Set X, IsOpen O ∧ ι x₀ ∈ O ∧
      ∀ z, ι z ∈ O → z ∈ (extChartAt I x₀).source ∧ (extChartAt I x₀ z, (0 : E)) ∈ V := by
  have hS : IsOpen ((extChartAt I x₀).source ∩ (fun z ↦ (extChartAt I x₀ z, (0 : E))) ⁻¹' V) :=
    ((continuousOn_extChartAt x₀).prodMk continuousOn_const).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) hV
  obtain ⟨O, hO, hOS⟩ := hι.isOpen_iff.mp hS
  refine ⟨O, hO, ?_, fun z hz ↦ ?_⟩
  · rw [← mem_preimage, hOS]
    exact ⟨mem_extChartAt_source x₀, hx₀⟩
  · rw [← mem_preimage, hOS] at hz
    exact hz

open Set in
/-- Let `ι : N → M` be inducing, write `χ` and `φ` for the preferred extended charts at `ι x₀`
and `x₀`, and let `c` be a partial homeomorphism with `((s₀, φ x₀), 0) ∈ c.source` and `T` an
open set containing `(s₀, χ (ι x₀))`. Then there are an open `S' ⊆ S` containing `s₀` and open
sets `O ⊆ O₁` of `M` containing `ι x₀`, with `O` in the source of `χ`, such that
`(s, χ x) ∈ T` for `s ∈ S'` and `x ∈ O`, and such that `ι z ∈ O₁` implies `z ∈ φ.source` and
`((s, φ z), 0) ∈ c.source` for every `s ∈ S'`. -/
theorem _root_.Topology.IsInducing.exists_isOpen_nhds_mapsTo_extChartAt_mem_source
    {F H' N P : Type*} [TopologicalSpace P] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 F H'} [TopologicalSpace N] [ChartedSpace H' N]
    {ι : N → M} (hι : Topology.IsInducing ι)
    {x₀ : N} {s₀ : P} {S : Set P} (hS : IsOpen S) (hs₀ : s₀ ∈ S)
    {c : OpenPartialHomeomorph ((P × F) × F) (P × E)}
    (hc : ((s₀, extChartAt I' x₀ x₀), 0) ∈ c.source)
    {T : Set (P × E)} (hT : IsOpen T) (hxT : (s₀, extChartAt I (ι x₀) (ι x₀)) ∈ T) :
    ∃ (S' : Set P) (O O₁ : Set M), IsOpen S' ∧ s₀ ∈ S' ∧ S' ⊆ S ∧
      IsOpen O ∧ ι x₀ ∈ O ∧ O ⊆ (extChartAt I (ι x₀)).source ∧
      IsOpen O₁ ∧ ι x₀ ∈ O₁ ∧ O ⊆ O₁ ∧
      MapsTo (Prod.map id (extChartAt I (ι x₀))) (S' ×ˢ O) T ∧
      ∀ s ∈ S', ∀ x, ι x ∈ O₁ →
        x ∈ (extChartAt I' x₀).source ∧ ((s, extChartAt I' x₀ x), 0) ∈ c.source := by
  let χ := extChartAt I (ι x₀)
  let φ := extChartAt I' x₀
  obtain ⟨S₁, V₁, hS₁, hV₁, hs₁, hV₁x, hSV₁⟩ := isOpen_prod_iff.1
    (c.open_source.preimage (by fun_prop : Continuous
      fun p : P × (F × F) ↦ ((p.1, p.2.1), p.2.2))) s₀ (φ x₀, 0) hc
  obtain ⟨S₂, V₂, hS₂, hV₂, hs₂, hV₂x, hSV₂⟩ := isOpen_prod_iff.1 hT s₀ (χ (ι x₀)) hxT
  obtain ⟨O₁, hO₁, hx₀O₁, hO₁V₁⟩ := hι.exists_isOpen_extChartAt_zero_mem hV₁ hV₁x
  let O := χ.source ∩ χ ⁻¹' V₂ ∩ O₁
  have hO : IsOpen O :=
    ((continuousOn_extChartAt (ι x₀)).isOpen_inter_preimage (isOpen_extChartAt_source _) hV₂).inter
      hO₁
  refine ⟨S ∩ S₁ ∩ S₂, O, O₁, (hS.inter hS₁).inter hS₂, ⟨⟨hs₀, hs₁⟩, hs₂⟩,
    fun _ hs ↦ hs.1.1, hO, ⟨⟨mem_extChartAt_source _, hV₂x⟩, hx₀O₁⟩, fun _ hx ↦ hx.1.1,
    hO₁, hx₀O₁, fun _ hx ↦ hx.2, ?_, ?_⟩
  · intro p hp
    exact hSV₂ (mk_mem_prod hp.1.2 hp.2.1.2)
  · intro s hs x hx
    exact ⟨(hO₁V₁ x hx).1, hSV₁ (mk_mem_prod hs.1.2 (hO₁V₁ x hx).2)⟩

namespace Manifold

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

/-- An extended chart centred in the left summand has the target of that summand's chart. -/
theorem extChartAt_target_sumInl (x : M) :
    (extChartAt I (Sum.inl x : M ⊕ M')).target = (extChartAt I x).target := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inl]

/-- An extended chart centred in the right summand has the target of that summand's chart. -/
theorem extChartAt_target_sumInr (x : M') :
    (extChartAt I (Sum.inr x : M ⊕ M')).target = (extChartAt I x).target := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inr]

/-- The inverse extended chart centred in the left summand lands in that summand. -/
theorem extChartAt_symm_sumInl (x : M) (z : E) :
    (extChartAt I (Sum.inl x : M ⊕ M')).symm z = Sum.inl ((extChartAt I x).symm z) := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inl]

/-- The inverse extended chart centred in the right summand lands in that summand. -/
theorem extChartAt_symm_sumInr (x : M') (z : E) :
    (extChartAt I (Sum.inr x : M ⊕ M')).symm z = Sum.inr ((extChartAt I x).symm z) := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inr]

end Manifold

/-- An extended chart target is measurable in the model space. -/
theorem measurableSet_extChartAt_target [MeasurableSpace E] [OpensMeasurableSpace E]
    (x : M) : MeasurableSet (extChartAt I x).target := by
  rw [extChartAt_target]
  exact ((chartAt H x).open_target.preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet

omit [ChartedSpace H M] in
/-- The coordinate expression `ψ.extend I ∘ u ∘ (φ.extend J).symm` of a map continuous on `s` is
continuous on its domain, the part of the extended target of `φ` over `s` where `u` maps into the
source of `ψ`. The two models may be over different fields. -/
theorem _root_.ContinuousOn.extend_comp_extend_symm {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜' E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners 𝕜' E' H'} {X : Type*} [TopologicalSpace X] {u : X → M} {s : Set X}
    (hu : ContinuousOn u s) (φ : OpenPartialHomeomorph X H') (ψ : OpenPartialHomeomorph M H) :
    ContinuousOn (ψ.extend I ∘ u ∘ (φ.extend J).symm)
      ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' (s ∩ u ⁻¹' ψ.source)) := by
  refine ψ.continuousOn_extend.comp (hu.comp (φ.continuousOn_extend_symm.mono
    Set.inter_subset_left) fun _ hz ↦ hz.2.1) fun _ hz ↦ ?_
  simpa using hz.2.2

/-- On a manifold with locally compact model, each extended chart target is locally compact: it is
the intersection of an open subset with the closed range of the model. -/
instance locallyCompactSpace_extChartAt_target [LocallyCompactSpace E] (x : M) :
    LocallyCompactSpace (extChartAt I x).target := by
  rw [extChartAt_target]
  exact ((chartAt H x).open_target.preimage I.continuous_symm).isLocallyClosed.inter
    I.isClosed_range.isLocallyClosed |>.locallyCompactSpace

/-- **The model space of a locally compact manifold is complete.** By Riesz's theorem a nonempty
locally compact manifold over a complete field is modelled on a finite-dimensional space
(`FiniteDimensional.of_locallyCompact_manifold`), which is complete. -/
theorem _root_.CompleteSpace.of_locallyCompact_manifold [CompleteSpace 𝕜] (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners 𝕜 E H) [Nonempty M]
    [LocallyCompactSpace M] : CompleteSpace E :=
  have := FiniteDimensional.of_locallyCompact_manifold M I
  FiniteDimensional.completeSpace 𝕜 E

/-- On a sigma-compact manifold with locally compact model, select a countable set of chart
centres whose chart sources cover the manifold, together with compact exhaustions of their chart
targets. The empty manifold uses the empty set of centres. -/
theorem exists_countable_chartExhaustion [LocallyCompactSpace E] [SigmaCompactSpace M] :
    ∃ s : Set M, s.Countable ∧ (∀ x : M, ∃ i : s, x ∈ (extChartAt I (i : M)).source) ∧
      Nonempty (∀ i : s, CompactExhaustion (extChartAt I (i : M)).target) := by
  have := ProperSpace.of_locallyCompactSpace 𝕜 (E := E)
  obtain ⟨s, hs, hcover⟩ := countable_cover_nhds_of_sigmaCompact
    (fun x : M ↦ extChartAt_source_mem_nhds (I := I) x)
  have hc : ∀ x : M, ∃ i : s, x ∈ (extChartAt I (i : M)).source := by
    intro x
    have hx : x ∈ ⋃ y ∈ s, (extChartAt I y).source := by rw [hcover]; trivial
    obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨⟨y, hy⟩, hx⟩
  exact ⟨s, hs, hc, ⟨fun i ↦ CompactExhaustion.choice (extChartAt I (i : M)).target⟩⟩

/-- The coordinate image of an open subset of a chart source is measurable, without a
measurable structure on the manifold. -/
theorem _root_.IsOpen.measurableSet_image_extChartAt_source_inter
    [MeasurableSpace E] [OpensMeasurableSpace E] {u : Set M} (hu : IsOpen u) (x : M) :
    MeasurableSet ((extChartAt I x) '' ((extChartAt I x).source ∩ u)) := by
  obtain ⟨v, hv, heq⟩ := continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := I) x) u hu
  rw [(extChartAt I x).image_source_inter_eq', Set.inter_comm, heq]
  exact hv.measurableSet.inter (measurableSet_extChartAt_target (I := I) x)

/-- A set is chart measurable when its part in each preferred chart has measurable coordinate
image. This condition does not install a measurable-space structure on the manifold. -/
def IsChartMeasurable (I : ModelWithCorners 𝕜 E H) [MeasurableSpace E] (s : Set M) : Prop :=
  ∀ x : M, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s)

/-- Chart measurability in the defining target-intersection form, without unfolding
the predicate. -/
theorem isChartMeasurable_def [MeasurableSpace E] (s : Set M) :
    IsChartMeasurable I s ↔
      ∀ x : M, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s) :=
  Iff.rfl

/-- The empty set is chart measurable for any measurable structure on the model space;
no `OpensMeasurableSpace` assumption is needed. -/
@[simp]
theorem isChartMeasurable_empty [MeasurableSpace E] :
    IsChartMeasurable I (∅ : Set M) := by
  intro x
  simp only [Set.preimage_empty, Set.inter_empty, MeasurableSet.empty]

/-- The whole manifold is chart measurable when open model sets are measurable. -/
@[simp]
theorem isChartMeasurable_univ [MeasurableSpace E] [OpensMeasurableSpace E] :
    IsChartMeasurable I (Set.univ : Set M) := by
  intro x
  simpa only [Set.preimage_univ, Set.inter_univ] using measurableSet_extChartAt_target (I := I) x

/-- Chart measurability is equivalent to measurability of the source-restricted chart images. -/
theorem isChartMeasurable_iff [MeasurableSpace E] (s : Set M) :
    IsChartMeasurable I s ↔
      ∀ x : M, MeasurableSet ((extChartAt I x) '' ((extChartAt I x).source ∩ s)) := by
  simp only [IsChartMeasurable, PartialEquiv.image_source_inter_eq']

/-- Open sets are chart measurable. -/
theorem _root_.IsOpen.isChartMeasurable [MeasurableSpace E] [OpensMeasurableSpace E]
    {s : Set M} (hs : IsOpen s) : IsChartMeasurable I s := by
  rw [isChartMeasurable_iff]
  exact fun x ↦ hs.measurableSet_image_extChartAt_source_inter x

/-- Chart measurability is closed under intersections. -/
theorem IsChartMeasurable.inter [MeasurableSpace E] {s t : Set M}
    (hs : IsChartMeasurable I s) (ht : IsChartMeasurable I t) :
    IsChartMeasurable I (s ∩ t) := by
  intro x
  rw [Set.preimage_inter, Set.inter_inter_distrib_left]
  exact (hs x).inter (ht x)

/-- Chart measurability is closed under unions. -/
theorem IsChartMeasurable.union [MeasurableSpace E] {s t : Set M}
    (hs : IsChartMeasurable I s) (ht : IsChartMeasurable I t) :
    IsChartMeasurable I (s ∪ t) := by
  intro x
  rw [Set.preimage_union, Set.inter_union_distrib_left]
  exact (hs x).union (ht x)

/-- Chart measurability is closed under countable indexed unions. -/
theorem IsChartMeasurable.iUnion [MeasurableSpace E] {ι : Type*} [Countable ι]
    {s : ι → Set M} (hs : ∀ i, IsChartMeasurable I (s i)) :
    IsChartMeasurable I (⋃ i, s i) := by
  intro x
  rw [Set.preimage_iUnion, Set.inter_iUnion]
  exact MeasurableSet.iUnion fun i ↦ hs i x

/-- Chart measurability is closed under differences. -/
theorem IsChartMeasurable.diff [MeasurableSpace E] {s t : Set M}
    (hs : IsChartMeasurable I s) (ht : IsChartMeasurable I t) :
    IsChartMeasurable I (s \ t) := by
  intro x
  simpa only [Set.preimage_sdiff, Set.inter_sdiff_distrib_left] using (hs x).diff (ht x)

/-- Chart measurability is closed under complements when open model sets are measurable. -/
theorem IsChartMeasurable.compl [MeasurableSpace E] [OpensMeasurableSpace E] {s : Set M}
    (hs : IsChartMeasurable I s) : IsChartMeasurable I sᶜ := by
  simpa only [Set.compl_eq_univ_sdiff] using (isChartMeasurable_univ (I := I)).diff hs

/-- A chart-measurable set contained in a chart source has measurable coordinate image. -/
theorem IsChartMeasurable.image_extChartAt [MeasurableSpace E] {s : Set M}
    (hs : IsChartMeasurable I s) (x : M) (hsub : s ⊆ (extChartAt I x).source) :
    MeasurableSet ((extChartAt I x) '' s) := by
  rw [(extChartAt I x).image_eq_target_inter_inv_preimage hsub]
  exact hs x

/-- Pulling a chart-measurable subset of one chart back along a map continuous on a
measurable parameter domain gives a measurable subset of that domain. No measurable structure on
the manifold or continuity outside the parameter domain is required. The parameter space only needs
open sets to be measurable. -/
theorem IsChartMeasurable.measurableSet_inter_preimage [MeasurableSpace E] [BorelSpace E]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Q : X → M} {D : Set X} {s : Set M} (hs : IsChartMeasurable I s) (hQ : ContinuousOn Q D)
    (hD : MeasurableSet D) (α : M) (hsource : s ⊆ (extChartAt I α).source) :
    MeasurableSet (D ∩ Q ⁻¹' s) := by
  classical
  let q : D → M := fun x ↦ Q x
  have hq : Continuous q := continuousOn_iff_continuous_domRestrict.mp hQ
  let U := q ⁻¹' (extChartAt I α).source
  let Ψ := extChartAt I α ∘ q
  have hU : IsOpen U := (isOpen_extChartAt_source α).preimage hq
  have hΨ : ContinuousOn Ψ U :=
    (continuousOn_extChartAt α).comp hq.continuousOn (fun _ hx ↦ hx)
  have hm : Measurable (U.piecewise Ψ (fun _ ↦ 0)) :=
    hΨ.measurable_piecewise continuousOn_const hU.measurableSet
  have heq : Set.EqOn (U.piecewise Ψ (fun _ ↦ 0)) Ψ U :=
    fun _ hx ↦ Set.piecewise_eq_of_mem U _ _ hx
  have he : U ∩ (U.piecewise Ψ (fun _ ↦ 0)) ⁻¹' ((extChartAt I α) '' s) = q ⁻¹' s := by
    rw [heq.inter_preimage_eq]
    simpa only [U, Ψ, Set.preimage_comp, Set.preimage_inter, Set.inter_comm] using
      congrArg (Set.preimage q) ((extChartAt I α).injOn.preimage_image_inter hsource)
  have hpre : MeasurableSet (q ⁻¹' s) := by
    rw [← he]
    exact hU.measurableSet.inter ((hs.image_extChartAt α hsource).preimage hm)
  rw [← Subtype.image_preimage_coe D (Q ⁻¹' s)]
  exact hD.subtype_image hpre

/-- Around any point `x` of an open set `V`, there is an open neighborhood `u ⊆ V` in the extended
chart source at `x` whose coordinate image lies in a compact subset `b` of `(extChartAt I x).target`
with `b ⊆ (extChartAt I x).symm ⁻¹' V`. The manifold need not be Hausdorff. -/
theorem exists_precompact_extChartAt_neighborhood_of_isOpen [LocallyCompactSpace H]
    {V : Set M} (hV : IsOpen V) {x : M} (hxV : x ∈ V) :
    ∃ u : Set M, ∃ b : Set E, IsOpen u ∧ x ∈ u ∧ u ⊆ V ∧ u ⊆ (extChartAt I x).source ∧
      IsCompact b ∧ b ⊆ (extChartAt I x).target ∧ b ⊆ (extChartAt I x).symm ⁻¹' V ∧
      (extChartAt I x) '' u ⊆ b := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨k, hk, hx, hs⟩ := exists_compact_subset
    ((isOpen_extChartAt_source (I := I) x).inter hV) ⟨mem_extChartAt_source x, hxV⟩
  have hsource : k ⊆ (extChartAt I x).source := fun _ hy ↦ (hs hy).1
  have hkV : k ⊆ V := fun _ hy ↦ (hs hy).2
  refine ⟨interior k, (extChartAt I x) '' k, isOpen_interior, hx, interior_subset.trans hkV,
    interior_subset.trans hsource,
    hk.image_of_continuousOn ((continuousOn_extChartAt x).mono hsource), ?_, ?_,
    Set.image_mono interior_subset⟩
  · exact (Set.image_mono hsource).trans (extChartAt I x).image_source_eq_target.subset
  · rintro _ ⟨y, hyk, rfl⟩
    rw [Set.mem_preimage, (extChartAt I x).left_inv (hsource hyk)]
    exact hkV hyk

/-- Every point has an open neighborhood whose extended-chart image is contained in a compact
subset of the chart target. The manifold need not be Hausdorff. -/
theorem exists_precompact_extChartAt_neighborhood [LocallyCompactSpace H] (x : M) :
    ∃ u : Set M, ∃ b : Set E, IsOpen u ∧ x ∈ u ∧ u ⊆ (extChartAt I x).source ∧
      IsCompact b ∧ b ⊆ (extChartAt I x).target ∧ (extChartAt I x) '' u ⊆ b := by
  obtain ⟨u, b, hu, hx, -, hsource, hb, htarget, -, himage⟩ :=
    exists_precompact_extChartAt_neighborhood_of_isOpen (I := I) isOpen_univ (Set.mem_univ x)
  exact ⟨u, b, hu, hx, hsource, hb, htarget, himage⟩

/-- Any open cover `V` of a compact set `s` admits a finite refinement by open chart neighborhoods
`u i ⊆ V (r i)` with compact coordinate bounds `b i` inside the corresponding chart targets and
inverse-chart preimages of `V (r i)`, without a Hausdorff assumption on the manifold. -/
theorem exists_finite_precompact_chart_cover_of_isOpen_cover [LocallyCompactSpace H]
    {s : Set M} (hs : IsCompact s) {κ : Type*} {V : κ → Set M}
    (hV : ∀ j, IsOpen (V j)) (hsV : s ⊆ ⋃ j, V j) :
    ∃ (n : ℕ) (r : Fin n → κ) (α : Fin n → M) (u : Fin n → Set M) (b : Fin n → Set E),
      (∀ i, α i ∈ V (r i) ∧ IsOpen (u i) ∧ u i ⊆ V (r i) ∧ u i ⊆ (extChartAt I (α i)).source ∧
        IsCompact (b i) ∧ b i ⊆ (extChartAt I (α i)).target ∧
        b i ⊆ (extChartAt I (α i)).symm ⁻¹' V (r i) ∧ (extChartAt I (α i)) '' u i ⊆ b i) ∧
      s ⊆ ⋃ i, u i := by
  classical
  choose j hj using fun x : s ↦ Set.mem_iUnion.mp (hsV x.property)
  choose u b hu hx huV hsource hb htarget hbV himage using fun x : s ↦
    exists_precompact_extChartAt_neighborhood_of_isOpen (I := I) (hV (j x)) (hj x)
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover u hu
    (fun x hxs ↦ Set.mem_iUnion.mpr ⟨⟨x, hxs⟩, hx ⟨x, hxs⟩⟩)
  let q : Fin t.card → s := fun i ↦ (t.equivFin.symm i).val
  refine ⟨t.card, fun i ↦ j (q i), fun i ↦ (q i : M), fun i ↦ u (q i), fun i ↦ b (q i), ?_, ?_⟩
  · exact fun i ↦ ⟨hj (q i), hu _, huV _, hsource _, hb _, htarget _, hbV _, himage _⟩
  · intro x hxs
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hxs)
    exact Set.mem_iUnion.mpr ⟨t.equivFin ⟨y, hy⟩, by simpa [q] using hxy⟩

/-- A compact set has a finite open chart cover with compact coordinate bounds inside the
corresponding chart targets, without a Hausdorff assumption on the manifold. -/
theorem exists_finite_precompact_chart_cover [LocallyCompactSpace H] {s : Set M}
    (hs : IsCompact s) :
    ∃ n : ℕ, ∃ α : Fin n → M, ∃ u : Fin n → Set M, ∃ b : Fin n → Set E,
      (∀ i, IsOpen (u i) ∧ u i ⊆ (extChartAt I (α i)).source ∧ IsCompact (b i) ∧
        b i ⊆ (extChartAt I (α i)).target ∧ (extChartAt I (α i)) '' u i ⊆ b i) ∧
      s ⊆ ⋃ i, u i := by
  obtain ⟨n, -, α, u, b, h, hs'⟩ := exists_finite_precompact_chart_cover_of_isOpen_cover (I := I)
    hs (V := fun _ : Unit ↦ Set.univ) (fun _ ↦ isOpen_univ)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨(), Set.mem_univ x⟩)
  exact ⟨n, α, u, b, fun i ↦ ⟨(h i).2.1, (h i).2.2.2.1, (h i).2.2.2.2.1, (h i).2.2.2.2.2.1,
    (h i).2.2.2.2.2.2.2⟩, hs'⟩

/-- The points of a chart source whose coordinates lie in a relatively open subset of the chart
target form an open subset of the manifold. -/
theorem isOpen_setOf_extChartAt_mem (x : M) {O : Set (extChartAt I x).target} (hO : IsOpen O) :
    IsOpen {y : M | ∃ hy : y ∈ (extChartAt I x).source,
      (⟨extChartAt I x y, (extChartAt I x).map_source hy⟩ : (extChartAt I x).target) ∈ O} := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hO
  have hset : {y : M | ∃ hy : y ∈ (extChartAt I x).source,
      (⟨extChartAt I x y, (extChartAt I x).map_source hy⟩ : (extChartAt I x).target) ∈
        Subtype.val ⁻¹' V} = (extChartAt I x).source ∩ extChartAt I x ⁻¹' V := by
    ext y
    exact ⟨fun ⟨hy, hyV⟩ ↦ ⟨hy, hyV⟩, fun ⟨hy, hyV⟩ ↦ ⟨hy, hyV⟩⟩
  rw [hset]
  exact isOpen_extChartAt_preimage' x hV

/-- For a point `c` of an open subset `U` and a relatively open subset `O` of the inherited
extended chart target `(extChartAt I c).target`, the points of `U` in the chart source at `c`
whose coordinates lie in `O` form an open subset of the ambient manifold `M`. -/
theorem isOpen_setOf_mem_opens_extChartAt_mem {U : TopologicalSpace.Opens M} (c : U)
    {O : Set (extChartAt I c).target} (hO : IsOpen O) :
    IsOpen {y : M | ∃ hyU : y ∈ U, ∃ hy : (⟨y, hyU⟩ : U) ∈ (extChartAt I c).source,
      (⟨extChartAt I c ⟨y, hyU⟩, (extChartAt I c).map_source hy⟩ :
        (extChartAt I c).target) ∈ O} := by
  let W : Set U := {q : U | ∃ hy : q ∈ (extChartAt I c).source,
    (⟨extChartAt I c q, (extChartAt I c).map_source hy⟩ : (extChartAt I c).target) ∈ O}
  convert U.isOpen.isOpenMap_subtypeVal W (isOpen_setOf_extChartAt_mem c hO) using 1
  ext y
  exact ⟨fun ⟨hyU, hy, hmem⟩ ↦ ⟨⟨y, hyU⟩, ⟨hy, hmem⟩, rfl⟩,
    by rintro ⟨⟨_, hyU⟩, ⟨hy, hmem⟩, rfl⟩; exact ⟨hyU, hy, hmem⟩⟩

/-- For inherited extended charts at `x : U'` and `c : U` and a relatively open subset `O` of
`(extChartAt I c).target`, the coordinate points in `(extChartAt I x).target` whose inverse-chart
images lie in `U`, in `(extChartAt I c).source`, and have `c`-coordinates in `O` form an open
subset of `(extChartAt I x).target`. -/
theorem isOpen_setOf_extChartAt_symm_mem {U' U : TopologicalSpace.Opens M} (x : U') (c : U)
    {O : Set (extChartAt I c).target} (hO : IsOpen O) :
    IsOpen {z : (extChartAt I x).target | ∃ hyU : ((extChartAt I x).symm z : M) ∈ U,
      ∃ hy : (⟨((extChartAt I x).symm z : M), hyU⟩ : U) ∈ (extChartAt I c).source,
        (⟨extChartAt I c ⟨((extChartAt I x).symm z : M), hyU⟩,
          (extChartAt I c).map_source hy⟩ : (extChartAt I c).target) ∈ O} :=
  (isOpen_setOf_mem_opens_extChartAt_mem c hO).preimage
    (continuous_subtypeVal.comp
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_extChartAt_symm x)))

/-- An open subset `u` of `(extChartAt I x).source` whose coordinate image lies in a compact
subset `b` of `(extChartAt I x).target` yields a compact piece
`K : TopologicalSpace.Compacts (extChartAt I x).target` whose relative interior contains the
coordinates of every point of `u`. -/
theorem exists_compacts_extChartAt_target_of_precompact {x : M} {u : Set M} {b : Set E}
    (hu : IsOpen u) (hsource : u ⊆ (extChartAt I x).source) (hb : IsCompact b)
    (htarget : b ⊆ (extChartAt I x).target) (himage : (extChartAt I x) '' u ⊆ b) :
    ∃ K : TopologicalSpace.Compacts (extChartAt I x).target,
      ∀ y ∈ u, ∃ hy : y ∈ (extChartAt I x).source,
        (⟨extChartAt I x y, (extChartAt I x).map_source hy⟩ :
          (extChartAt I x).target) ∈ interior (K : Set (extChartAt I x).target) := by
  have hK : IsCompact (Subtype.val ⁻¹' b : Set (extChartAt I x).target) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.mpr htarget]
    exact hb
  refine ⟨⟨_, hK⟩, fun y hyu ↦ ⟨hsource hyu, ?_⟩⟩
  have hO : IsOpen {z : (extChartAt I x).target | (extChartAt I x).symm z ∈ u} :=
    hu.preimage (continuousOn_iff_continuous_domRestrict.mp (continuousOn_extChartAt_symm x))
  refine interior_maximal (fun z hz ↦ ?_) hO ?_
  · have hmem := himage (Set.mem_image_of_mem _ hz)
    rwa [(extChartAt I x).right_inv z.property] at hmem
  · simpa only [Set.mem_ofPred_eq, (extChartAt I x).left_inv (hsource hyu)] using hyu

/-- A compact manifold modelled on a locally compact space is covered by the relative interiors
of finitely many compact subsets of extended chart targets. -/
theorem exists_finite_compact_chart_cover [CompactSpace M] [LocallyCompactSpace H] :
    ∃ (N : ℕ) (c : Fin N → M) (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target),
      ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
        (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
          (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target) := by
  obtain ⟨N, α, u, b, hu, hs⟩ := exists_finite_precompact_chart_cover (I := I)
    (isCompact_univ : IsCompact (Set.univ : Set M))
  choose K hK using fun i ↦ exists_compacts_extChartAt_target_of_precompact (I := I) (x := α i)
    (hu i).1 (hu i).2.1 (hu i).2.2.1 (hu i).2.2.2.1 (hu i).2.2.2.2
  refine ⟨N, α, K, fun y ↦ ?_⟩
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  exact ⟨i, hK i y hyi⟩

/-- **Existence of finite compact chart covers subordinate to an open cover.** On a compact
manifold modelled on a locally compact space `H`, any open cover `U` of `M` admits a finite
refinement by inherited extended charts at points `c i : U (r i)` with compact coordinate pieces
`K i` whose relative interiors cover `M`, including boundary and corner charts. -/
theorem exists_finite_compact_chart_cover_of_opens_cover [CompactSpace M] [LocallyCompactSpace H]
    {κ : Type*} (U : κ → TopologicalSpace.Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    ∃ (N : ℕ) (r : Fin N → κ) (c : ∀ i, U (r i))
      (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target),
      ∀ y : M, ∃ i, ∃ hyU : y ∈ U (r i),
        ∃ hy : (⟨y, hyU⟩ : U (r i)) ∈ (extChartAt I (c i)).source,
          (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
            (extChartAt I (c i)).target) ∈
            interior (K i : Set (extChartAt I (c i)).target) := by
  obtain ⟨N, r, α, u, b, h, hs⟩ := exists_finite_precompact_chart_cover_of_isOpen_cover (I := I)
    (isCompact_univ : IsCompact (Set.univ : Set M)) (fun j ↦ (U j).isOpen)
    (fun y _ ↦ Set.mem_iUnion.mpr (hcover y))
  let c : ∀ i, U (r i) := fun i ↦ ⟨α i, (h i).1⟩
  choose K hK using fun i ↦ exists_compacts_extChartAt_target_of_precompact (I := I) (x := c i)
    (u := Subtype.val ⁻¹' u i) (b := b i)
    ((h i).2.1.preimage continuous_subtypeVal)
    (fun q hq ↦ ((U (r i)).extChartAt_source_eq (c i) q).mpr ((h i).2.2.2.1 hq))
    (h i).2.2.2.2.1
    (fun z hz ↦ by
      rw [(U (r i)).extChartAt_target_eq (c i)]
      exact ⟨(h i).2.2.2.2.2.1 hz, (h i).2.2.2.2.2.2.1 hz⟩)
    (by
      rintro _ ⟨q, hq, rfl⟩
      rw [(U (r i)).extChartAt_apply (c i) q]
      exact (h i).2.2.2.2.2.2.2 (Set.mem_image_of_mem _ hq))
  refine ⟨N, r, c, K, fun y ↦ ?_⟩
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  have hyU : y ∈ U (r i) := (h i).2.2.1 hyi
  exact ⟨i, hyU, hK i ⟨y, hyU⟩ hyi⟩

/-- If every point of `M` has coordinates in some set `S i` of an inherited extended chart at
`c i : U i`, then the open sets `U i` cover `M`. -/
theorem cover_of_extChartAt_cover {ι : Type*} {U : ι → TopologicalSpace.Opens M}
    {c : ∀ i, U i} {S : ∀ i, Set (extChartAt I (c i)).target}
    (hS : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
        (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
          (extChartAt I (c i)).target) ∈ S i) :
    ∀ y : M, ∃ i, y ∈ U i :=
  fun y ↦ let ⟨i, hyU, _⟩ := hS y; ⟨i, hyU⟩

/-- If the relative interiors of coordinate sets `S i` in inherited extended charts cover `M`, so do
the sets `S i` themselves. -/
theorem extChartAt_cover_of_interior_cover {ι : Type*} {U : ι → TopologicalSpace.Opens M}
    {c : ∀ i, U i} {S : ∀ i, Set (extChartAt I (c i)).target}
    (hS : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
        (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
          (extChartAt I (c i)).target) ∈ interior (S i)) :
    ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
        (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
          (extChartAt I (c i)).target) ∈ S i :=
  fun y ↦ (hS y).imp fun _ ⟨hyU, hy, hyS⟩ ↦ ⟨hyU, hy, interior_subset hyS⟩

/-- A *compact chart atlas* of `M`: finitely many points `center i` of `M` with compact subsets
`piece i` of the extended chart targets at them, whose relative interiors cover `M`. Every compact
manifold modelled on a locally compact space has one (`TauCeti.CompactChartAtlas.instNonempty`). -/
structure CompactChartAtlas (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The index type of the atlas. -/
  ι : Type
  /-- The atlas is finite. -/
  [fintype : Fintype ι]
  /-- The chart centers. -/
  center : ι → M
  /-- The compact coordinate pieces. -/
  piece : ∀ i, TopologicalSpace.Compacts (extChartAt I (center i)).target
  /-- The relative interiors of the pieces cover the manifold. -/
  interior_cover : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (center i)).source,
    (⟨extChartAt I (center i) y, (extChartAt I (center i)).map_source hy⟩ :
      (extChartAt I (center i)).target) ∈ interior (piece i : Set (extChartAt I (center i)).target)

attribute [instance] CompactChartAtlas.fintype

/-- **Existence of compact chart atlases.** A compact manifold modelled on a locally compact space
has a compact chart atlas. -/
instance CompactChartAtlas.instNonempty [CompactSpace M] [LocallyCompactSpace H] :
    Nonempty (CompactChartAtlas I M) := by
  obtain ⟨N, c, K, hK⟩ := exists_finite_compact_chart_cover (I := I) (M := M)
  exact ⟨⟨Fin N, c, K, hK⟩⟩

/-- A locally compact, sigma-compact Hausdorff manifold has a locally finite cover by compact
coordinate sets in preferred extended charts. Their inverse images cover the manifold, including
its boundary when the model has one. -/
theorem exists_locallyFinite_compact_extChartAt_cover [LocallyCompactSpace H]
    [SigmaCompactSpace M] [T2Space M] :
    ∃ (α : Type u) (c : α → M)
      (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target),
      LocallyFinite (fun i ↦ (extChartAt I (c i)).symm ''
        (Subtype.val '' (K i : Set (extChartAt I (c i)).target))) ∧
      (⋃ i, (extChartAt I (c i)).symm ''
        (Subtype.val '' (K i : Set (extChartAt I (c i)).target))) = Set.univ := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨α, c, A, hA, hcover, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis fun x : M ↦
      (compact_basis_nhds x).restrict_subset (extChartAt_source_mem_nhds (I := I) x)
  let B (i : α) := (extChartAt I (c i)) '' A i
  have hB (i : α) : IsCompact (B i) :=
    (hA i).1.2.image_of_continuousOn ((continuousOn_extChartAt _).mono (hA i).2)
  have hBt (i : α) : B i ⊆ (extChartAt I (c i)).target :=
    (Set.image_mono (hA i).2).trans (extChartAt I (c i)).image_source_eq_target.subset
  let K (i : α) : TopologicalSpace.Compacts (extChartAt I (c i)).target :=
    ⟨Subtype.val ⁻¹' B i,
      Topology.IsInducing.subtypeVal.isCompact_preimage' (hB i)
        (by simpa only [Subtype.range_coe] using hBt i)⟩
  have hKA (i : α) :
      (extChartAt I (c i)).symm ''
        (Subtype.val '' (K i : Set (extChartAt I (c i)).target)) = A i := by
    dsimp only [K, TopologicalSpace.Compacts.coe_mk]
    rw [Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hBt i)]
    exact (extChartAt I (c i)).symm_image_image_of_subset_source (hA i).2
  exact ⟨α, c, K, by simpa only [hKA] using hlf, by simpa only [hKA] using hcover⟩

variable [MeasurableSpace M] [BorelSpace M]

section BorelModel

/-- The Borel measurable space on the model vector space, used in this file. -/
local instance extChartAtMeasurableSpaceE : MeasurableSpace E := borel E

/-- The model vector space's measurable space is its Borel measurable space. -/
local instance extChartAtBorelSpaceE : BorelSpace E := ⟨rfl⟩

/-- The extended chart at `x`, restricted to its source, is a measurable embedding for the Borel
measurable spaces. -/
theorem measurableEmbedding_extChartAt_restrict (x : M) :
    MeasurableEmbedding ((extChartAt I x).source.domRestrict (extChartAt I x)) := by
  -- The extended chart is continuous in both directions, so it is a partial homeomorphism onto
  -- its (not necessarily open) target. `e` is built on the very `PartialEquiv` `extChartAt I x`,
  -- so `e.isEmbedding_restrict` is a statement about the map appearing in the goal.
  let e : PartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I x
      continuousOn_toFun := continuousOn_extChartAt x
      continuousOn_invFun := continuousOn_extChartAt_symm x }
  have hrange :
      MeasurableSet (Set.range ((extChartAt I x).source.domRestrict (extChartAt I x))) := by
    rw [Set.range_domRestrict, PartialEquiv.image_source_eq_target]
    exact measurableSet_extChartAt_target x
  exact e.isEmbedding_restrict.measurableEmbedding hrange

/-- For Borel measurable spaces on the manifold and on the model space, a subset of an extended
chart's source is measurable exactly when its image in the model space is measurable. -/
theorem measurableSet_image_extChartAt_iff [MeasurableSpace E] [BorelSpace E] {s : Set M} (x : M)
    (hsource : s ⊆ (extChartAt I x).source) :
    MeasurableSet ((extChartAt I x) '' s) ↔ MeasurableSet s := by
  obtain rfl : ‹MeasurableSpace E› = extChartAtMeasurableSpaceE := ‹BorelSpace E›.measurable_eq
  have himage : (extChartAt I x) '' s =
      (extChartAt I x).source.domRestrict (extChartAt I x) '' (Subtype.val ⁻¹' s) := by
    rw [Set.image_domRestrict, Set.inter_eq_left.mpr hsource]
  rw [himage, (measurableEmbedding_extChartAt_restrict (I := I) x).measurableSet_image,
    ← (MeasurableEmbedding.subtypeVal (isOpen_extChartAt_source (I := I) x).measurableSet)
      |>.measurableSet_image, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsource]

/-- For the Borel measurable space on the manifold, the image of a measurable subset of an
extended chart's source is measurable in the model space, for any measurable space structure on
it in which open sets are measurable. -/
theorem _root_.MeasurableSet.image_extChartAt [MeasurableSpace E] [OpensMeasurableSpace E]
    {s : Set M} (hs : MeasurableSet s) (x : M)
    (hsource : s ⊆ (extChartAt I x).source) : MeasurableSet ((extChartAt I x) '' s) :=
  OpensMeasurableSpace.borel_le _ <| by
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    exact (measurableSet_image_extChartAt_iff x hsource).mpr hs

end BorelModel

/-- A Borel-measurable subset of the manifold is chart measurable whenever open model sets
are measurable. -/
theorem _root_.MeasurableSet.isChartMeasurable [MeasurableSpace E] [OpensMeasurableSpace E]
    {s : Set M} (hs : MeasurableSet s) : IsChartMeasurable I s := by
  rw [isChartMeasurable_iff]
  intro x
  exact ((isOpen_extChartAt_source (I := I) x).measurableSet.inter hs).image_extChartAt
    (I := I) x Set.inter_subset_left

/-- In a zero-dimensional charted manifold every preferred chart source is a singleton. -/
theorem extChartAt_source_zeroDim {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Subsingleton E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    (extChartAt I x).source = {x} := by
  ext y
  constructor
  · intro hy
    exact (extChartAt I x).injOn hy (mem_extChartAt_source x)
      (Subsingleton.elim _ _)
  · rintro rfl
    exact mem_extChartAt_source y

section BallInterRange

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A small ball about the chart point of `x`, intersected with the model range, lies in the chart
target and over any prescribed neighbourhood of `x`. -/
theorem exists_ball_inter_range_subset_extChartAt {x : M} {S : Set M} (hS : S ∈ 𝓝 x) :
    ∃ ε > 0, Metric.ball (extChartAt I x x) ε ∩ Set.range I ⊆
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' S := by
  rw [← Metric.mem_nhdsWithin_iff]
  refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
  rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x] at hS
  exact hS

/-- A ball of positive radius about the chart point of `x`, intersected with the model range, is
convex, has unique derivatives and contains the chart point. -/
theorem convex_uniqueDiffOn_ball_inter_range_extChartAt (x : M) {ε : ℝ} (hε : 0 < ε) :
    Convex ℝ (Metric.ball (extChartAt I x x) ε ∩ Set.range I) ∧
      UniqueDiffOn ℝ (Metric.ball (extChartAt I x x) ε ∩ Set.range I) ∧
      extChartAt I x x ∈ Metric.ball (extChartAt I x x) ε ∩ Set.range I := by
  refine ⟨(convex_ball _ _).inter I.convex_range, ?_, Metric.mem_ball_self hε,
    extChartAt_target_subset_range x (mem_extChartAt_target x)⟩
  rw [Set.inter_comm]
  exact I.uniqueDiffOn.inter Metric.isOpen_ball

end BallInterRange

/-- Every charted manifold modelled on a zero-dimensional vector space has the discrete topology. -/
protected theorem _root_.ModelWithCorners.discreteTopology {𝕜 E H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Subsingleton E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :
    DiscreteTopology M :=
  discreteTopology_iff_isOpen_singleton.mpr fun x ↦
    extChartAt_source_zeroDim (I := I) x ▸ isOpen_extChartAt_source (I := I) x

/-- A neighbourhood of the chart point within the model range on which flat arguments in a
chart apply: it lies in the chart target, is convex with unique derivatives, and its interior
accumulates at the chart point. It is the intersection of a small ball with `range I`, so it
need not be open when `M` has boundary or corners. -/
theorem exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] (x₀ : M) :
    ∃ s : Set E, s ⊆ (extChartAt I x₀).target ∧ UniqueDiffOn ℝ s ∧ Convex ℝ s ∧
      s ∈ 𝓝[Set.range I] extChartAt I x₀ x₀ ∧ extChartAt I x₀ x₀ ∈ s ∧
      extChartAt I x₀ x₀ ∈ closure (interior s) := by
  obtain ⟨ε, hε, hsub⟩ : ∃ ε > 0, Metric.ball (extChartAt I x₀ x₀) ε ∩ Set.range I ⊆
      (extChartAt I x₀).target :=
    Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin x₀)
  obtain ⟨hconv, hu, hx⟩ := convex_uniqueDiffOn_ball_inter_range_extChartAt (I := I) x₀ hε
  refine ⟨Metric.ball (extChartAt I x₀ x₀) ε ∩ Set.range I, hsub, hu, hconv, ?_, hx, ?_⟩
  · rw [Set.inter_comm]
    exact inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  · rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact Metric.isOpen_ball.inter_closure
      ⟨Metric.mem_ball_self hε, I.range_subset_closure_interior hx.2⟩

/-- Every point of a chart target has a convex neighbourhood within the target. The target is
relatively open in the convex range of the model, so a small ball intersected with `range I`
works; it need not be open when `M` has boundary or corners. -/
theorem exists_convex_subset_mem_nhdsWithin_extChartAt_target {𝕜 E H M : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
    {x : M} {z : E} (hz : z ∈ (extChartAt I x).target) :
    ∃ t ⊆ (extChartAt I x).target, Convex ℝ t ∧ t ∈ 𝓝[(extChartAt I x).target] z := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin_of_mem hz)
  exact ⟨Metric.ball z r ∩ Set.range I, hrs, (convex_ball z r).inter I.convex_range,
    mem_nhdsWithin.mpr ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      fun y hy ↦ ⟨hy.1, extChartAt_target_subset_range x hy.2⟩⟩⟩

section ClosedBall

open Metric Set

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- Around a point `x` of an open set `U` of a boundaryless manifold, some bump function in the
chart at `x` has its closed outer ball inside the chart target, with image under the inverse chart
inside `U`. -/
theorem exists_contDiffBump_extChartAt_subset [BoundarylessManifold I M] {U : Set M}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ ρ : ContDiffBump (extChartAt I x x),
      closedBall (extChartAt I x x) ρ.rOut ⊆ (extChartAt I x).target ∧
        (extChartAt I x).symm '' closedBall (extChartAt I x x) ρ.rOut ⊆ U := by
  have hU' : (extChartAt I x).symm ⁻¹' U ∈ 𝓝 (extChartAt I x x) :=
    (continuousAt_extChartAt_symm x).preimage_mem_nhds
      (by rw [extChartAt_to_inv]; exact hU.mem_nhds hx)
  have ht : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 ((I.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hU')
  have hball : closedBall (extChartAt I x x) (r / 2) ⊆
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrU
  refine ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, fun p hp ↦ (hball hp).1, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (hball hp).2

/-- The image under the inverse chart of a closed ball in the chart target is compact. -/
theorem isCompact_extChartAt_symm_image_closedBall [FiniteDimensional ℝ E] {r : ℝ}
    (hr : closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target) :
    IsCompact ((extChartAt I x).symm '' closedBall (extChartAt I x x) r) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hr)

end ClosedBall

section SelfModel

variable {𝕜 E N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace N] [ChartedSpace E N] {z : N}

/-- On a manifold modelled on its model space, the inverse of the preferred extended chart is the
inverse of the preferred chart. -/
theorem extChartAt_model_symm_eq_chartAt_symm :
    ((extChartAt 𝓘(𝕜, E) z).symm : E → N) = (chartAt E z).symm := by
  ext; simp

/-- On a manifold modelled on its model space, the preferred extended chart sends every point to
the same coordinate as the preferred chart. -/
theorem extChartAt_model_apply_eq_chartAt_apply (x : N) :
    extChartAt 𝓘(𝕜, E) z x = chartAt E z x := by
  simp

end SelfModel

end TauCeti

namespace TopologicalSpace.Opens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An ambient coordinate change into a chart on an open subset tends into the inherited
chart target whenever the represented point belongs to that subset and chart source. -/
theorem tendsto_extChartAt_restrict (U : Opens M) (x : M) (y : U) {z : E}
    (hz : z ∈ (extChartAt I x).target)
    (hy : (extChartAt I x).symm z ∈ U)
    (hys : (extChartAt I x).symm z ∈ (extChartAt I (y : M)).source) :
    Filter.Tendsto (fun w ↦ extChartAt I (y : M) ((extChartAt I x).symm w))
      (𝓝[(extChartAt I x).target] z)
      (𝓝[(extChartAt I y).target] extChartAt I (y : M) ((extChartAt I x).symm z)) := by
  have hφ := continuousOn_extChartAt_symm (I := I) x z hz
  have hψ := (continuousOn_extChartAt (I := I) (y : M)).continuousAt
    ((isOpen_extChartAt_source (I := I) (y : M)).mem_nhds hys)
  refine tendsto_nhdsWithin_iff.mpr ⟨hψ.tendsto.comp hφ, ?_⟩
  have hU := hφ.eventually (U.isOpen.mem_nhds hy)
  have hS := hφ.eventually ((isOpen_extChartAt_source (I := I) (y : M)).mem_nhds hys)
  filter_upwards [hU, hS] with w hwU hwS
  rw [U.extChartAt_target_eq y]
  refine ⟨(extChartAt I (y : M)).map_source hwS, ?_⟩
  rw [Set.mem_preimage, (extChartAt I (y : M)).left_inv hwS]
  -- The eventual membership proof is expressed using the underlying carrier of the open set.
  change U.carrier.Mem ((extChartAt I x).symm w)
  exact hwU

/-- Every inherited chart on an open subset of a normed space reads off ambient coordinates. -/
theorem extChartAt_opens_apply (U : Opens E) (p q : U) :
    extChartAt 𝓘(𝕜, E) p q = q.val := by
  simp [extChartAt, Opens.chartAt_eq]

/-- Every inherited source chart of an open subset of a normed space has that open subset as
its extended target. -/
theorem extChartAt_opens_target (U : Opens E) (x : U) :
    (extChartAt 𝓘(𝕜, E) x).target = (U : Set E) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

/-- All charts of an open subset of a normed space are the same restriction of the identity. -/
theorem chartAt_opens_model_space_eq {U : Opens E} (x y : U) : chartAt E x = chartAt E y := by
  simp only [Opens.chartAt_eq, chartAt_self_eq]

/-- On an open subset of a normed space, every inverse extended chart sends a point of the subset
to itself. -/
theorem extChartAt_opens_model_space_symm_apply {U : Opens E} (x : U) {z : E} (hz : z ∈ U) :
    (extChartAt 𝓘(𝕜, E) x).symm z = ⟨z, hz⟩ :=
  Subtype.ext ((coe_extChartAt_symm_apply U x (by rwa [extChartAt_opens_target])).trans
    (by simp))

/-- The target of an inherited chart is canonically homeomorphic to the open source. -/
noncomputable def openChartTargetHomeomorph (U : Opens E) (x : U) :
    (extChartAt 𝓘(𝕜, E) x).target ≃ₜ U :=
  Homeomorph.setCongr (extChartAt_opens_target U x)

/-- The chart-target homeomorphism retains the ambient coordinate value. -/
theorem coe_openChartTargetHomeomorph_apply (U : Opens E) (x : U)
    (z : (extChartAt 𝓘(𝕜, E) x).target) :
    ((U.openChartTargetHomeomorph (𝕜 := 𝕜) x z : U) : E) = z := by
  -- The set-congruence homeomorphism changes only the membership proof.
  unfold openChartTargetHomeomorph
  rfl

end TopologicalSpace.Opens

open scoped ContDiff

namespace OpenPartialHomeomorph

section Extend

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]

/-- Criterion for `z ∈ interior ((φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U)` via `𝓝`. -/
theorem mem_interior_extend_target_inter_preimage (φ : OpenPartialHomeomorph M H) {U : Set M}
    {z : E} (hzt : (φ.extend I).target ∈ 𝓝 z) (hU : U ∈ 𝓝 ((φ.extend I).symm z)) :
    z ∈ interior ((φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U) :=
  mem_interior_iff_mem_nhds.2
    (Filter.inter_mem hzt
      (((φ.continuousOn_extend_symm (I := I)).continuousAt hzt).preimage_mem_nhds hU))

/-- Extending `φ : OpenPartialHomeomorph M E` by `𝓘(𝕜, E)` gives `φ.toPartialEquiv`. -/
theorem extend_modelWithCornersSelf (φ : OpenPartialHomeomorph M E) :
    φ.extend 𝓘(𝕜, E) = φ.toPartialEquiv := by
  rw [OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]

/-- Openness of `(φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U` for boundaryless `I` and
open `U`. -/
theorem isOpen_extend_target_inter_preimage [I.Boundaryless] (φ : OpenPartialHomeomorph M H)
    {U : Set M} (hU : IsOpen U) :
    IsOpen ((φ.extend I).target ∩ (φ.extend I).symm ⁻¹' U) :=
  (φ.continuousOn_extend_symm (I := I)).isOpen_inter_preimage (φ.isOpen_extend_target (I := I)) hU

/-- Continuity of `ψ.extend I' ∘ u ∘ (φ.extend I).symm` on subsets of the chart overlap domain. -/
theorem continuousOn_extend_comp_symm {𝕜' E' H' N : Type*} [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup E'] [NormedSpace 𝕜' E'] [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜' E' H'} [TopologicalSpace N]
    (φ : OpenPartialHomeomorph M H) (ψ : OpenPartialHomeomorph N H') {u : M → N} {s : Set M}
    (hc : ContinuousOn u s)
    {W : Set E} (hW : W ⊆ (φ.extend I).target ∩ (φ.extend I).symm ⁻¹' (s ∩ u ⁻¹' ψ.source)) :
    ContinuousOn (ψ.extend I' ∘ u ∘ (φ.extend I).symm) W :=
  ((ψ.continuousOn_extend (I := I')).mono ψ.extend_source.ge).comp
    (hc.comp ((φ.continuousOn_extend_symm (I := I)).mono (hW.trans Set.inter_subset_left))
      fun _ hw ↦ (hW hw).2.1) fun _ hw ↦ (hW hw).2.2

end Extend

section ExtendTrans

variable {𝕜 E F H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [TopologicalSpace H]
  [TopologicalSpace M]

/-- A chart `c` of `M`, read in the vector space `E` of a boundaryless model `I` and then moved to
`F` by a homeomorphism `Ψ`. Its coordinates are `Ψ ∘ c.extend I`. -/
noncomputable def extendTrans (c : OpenPartialHomeomorph M H) (I : ModelWithCorners 𝕜 E H)
    [I.Boundaryless] (Ψ : E ≃ₜ F) : OpenPartialHomeomorph M F :=
  (c.trans I.toHomeomorph.toOpenPartialHomeomorph).trans Ψ.toOpenPartialHomeomorph

variable (c : OpenPartialHomeomorph M H) (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
  (Ψ : E ≃ₜ F)

/-- The source of `c.extendTrans I Ψ` is the source of `c`. -/
@[simp]
theorem extendTrans_source : (c.extendTrans I Ψ).source = c.source := by
  simp [extendTrans, mfld_simps]

/-- The target of `c.extendTrans I Ψ` is the target of `c`, read in `E` and moved by `Ψ`. -/
@[simp]
theorem extendTrans_target :
    (c.extendTrans I Ψ).target = Ψ.symm ⁻¹' (I.symm ⁻¹' c.target) := by
  ext v
  simp [extendTrans, mfld_simps, ModelWithCorners.toHomeomorph_symm_apply]

/-- The chart `c.extendTrans I Ψ` reads a point through `c`, then `I`, then `Ψ`. -/
@[simp]
theorem extendTrans_apply (w : M) : c.extendTrans I Ψ w = Ψ (I (c w)) := by
  simp [extendTrans, mfld_simps, ModelWithCorners.toHomeomorph_apply]

/-- The inverse of `c.extendTrans I Ψ` is the inverse of `Ψ`, then of `I`, then of `c`. -/
@[simp]
theorem extendTrans_symm_apply (v : F) :
    (c.extendTrans I Ψ).symm v = c.symm (I.symm (Ψ.symm v)) := by
  simp [extendTrans, mfld_simps, ModelWithCorners.toHomeomorph_symm_apply]

/-- The coordinates of `c.extendTrans I Ψ` are those of the extended chart `c.extend I`, moved
by `Ψ`. -/
theorem coe_extendTrans : ⇑(c.extendTrans I Ψ) = Ψ ∘ c.extend I := funext fun _ ↦ by simp

/-- Moved by the identity, the chart `c.extendTrans I` is the extended chart `c.extend I`. -/
theorem toPartialEquiv_extendTrans_refl :
    (c.extendTrans I (Homeomorph.refl E)).toPartialEquiv = c.extend I :=
  PartialEquiv.ext (fun w ↦ by simp) (fun v ↦ by simp) (by simp)

/-- Moved by the identity, the coordinates of `c.extendTrans I` are those of the extended chart
`c.extend I`. -/
theorem coe_extendTrans_refl : ⇑(c.extendTrans I (Homeomorph.refl E)) = c.extend I :=
  congrArg (⇑) (c.toPartialEquiv_extendTrans_refl I)

/-- Moved by the identity, the inverse of `c.extendTrans I` is that of `c.extend I`. -/
theorem coe_symm_extendTrans_refl :
    ⇑(c.extendTrans I (Homeomorph.refl E)).symm = (c.extend I).symm :=
  congrArg (fun e : PartialEquiv M E ↦ ⇑e.symm) (c.toPartialEquiv_extendTrans_refl I)

/-- A chart with values in a normed space, read in its own self model and moved by the identity,
is the chart itself. -/
@[simp]
theorem extendTrans_modelWithCornersSelf_refl (e : OpenPartialHomeomorph M E) :
    e.extendTrans 𝓘(𝕜, E) (Homeomorph.refl E) = e := by
  refine OpenPartialHomeomorph.ext _ _ (fun w ↦ ?_) (fun v ↦ ?_) (extendTrans_source _ _ _)
  · simp
  · simp

/-- The transition map between two charts `c.extendTrans I Ψ` is `C^m` when `c` runs over the
maximal atlas of `M` and `Ψ` over homeomorphisms that are `C^m` with `C^m` inverses. -/
theorem contDiffOn_extendTrans_comp_symm [NormedSpace 𝕜 F] [ChartedSpace H M] {m : ℕ∞ω}
    {c₁ c₂ : OpenPartialHomeomorph M H} (hc₁ : c₁ ∈ IsManifold.maximalAtlas I m M)
    (hc₂ : c₂ ∈ IsManifold.maximalAtlas I m M) {Ψ₁ Ψ₂ : E ≃ₜ F}
    (hΨ₁ : ContDiff 𝕜 m Ψ₁.symm) (hΨ₂ : ContDiff 𝕜 m Ψ₂) :
    ContDiffOn 𝕜 m (c₂.extendTrans I Ψ₂ ∘ (c₁.extendTrans I Ψ₁).symm)
      ((c₁.extendTrans I Ψ₁).symm ≫ₕ c₂.extendTrans I Ψ₂).source := by
  have hmaps : Set.MapsTo Ψ₁.symm ((c₁.extendTrans I Ψ₁).symm ≫ₕ c₂.extendTrans I Ψ₂).source
      (I.extendCoordChange c₁ c₂).source := by
    intro v hv
    simp only [extendTrans, mfld_simps, ModelWithCorners.toHomeomorph_symm_apply] at hv ⊢
    exact ⟨⟨by simp [I.range_eq_univ], hv.1⟩, hv.2⟩
  refine (hΨ₂.comp_contDiffOn ((I.contDiffOn_extendCoordChange hc₁ hc₂).comp
    hΨ₁.contDiffOn hmaps)).congr fun v _ ↦ ?_
  simp [mfld_simps]

end ExtendTrans

section IsExtendTransChart

variable {𝕜 E F H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- `e` is a chart `c.extendTrans I Ψ`: a chart `c` of `M` from its maximal atlas for `C^m`, read in
the model vector space `E` and moved to `F` by a `C^m` homeomorphism `Ψ` with `C^m` inverse. The
transition maps between such charts are `C^m`
(`OpenPartialHomeomorph.contDiffOn_extendTrans_comp_symm`). -/
def IsExtendTransChart (e : OpenPartialHomeomorph M F) (I : ModelWithCorners 𝕜 E H)
    [I.Boundaryless] (m : ℕ∞ω) : Prop :=
  ∃ (c : OpenPartialHomeomorph M H) (Ψ : E ≃ₜ F),
    c ∈ IsManifold.maximalAtlas I m M ∧ ContDiff 𝕜 m Ψ ∧ ContDiff 𝕜 m Ψ.symm ∧
      e = c.extendTrans I Ψ

variable {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {m : ℕ∞ω}

/-- Characterisation of `OpenPartialHomeomorph.IsExtendTransChart`: `e` is `c.extendTrans I Ψ` for
a chart `c` from the maximal atlas for `C^m` and a `C^m` homeomorphism `Ψ` with `C^m` inverse. -/
theorem isExtendTransChart_iff {e : OpenPartialHomeomorph M F} :
    e.IsExtendTransChart I m ↔ ∃ (c : OpenPartialHomeomorph M H) (Ψ : E ≃ₜ F),
      c ∈ IsManifold.maximalAtlas I m M ∧ ContDiff 𝕜 m Ψ ∧ ContDiff 𝕜 m Ψ.symm ∧
        e = c.extendTrans I Ψ :=
  Iff.rfl

/-- A chart `c` from the maximal atlas for `C^m`, moved by a `C^m` homeomorphism `Ψ` with `C^m`
inverse, satisfies `OpenPartialHomeomorph.IsExtendTransChart`. -/
theorem isExtendTransChart_extendTrans {c : OpenPartialHomeomorph M H}
    (hc : c ∈ IsManifold.maximalAtlas I m M) {Ψ : E ≃ₜ F} (hΨ : ContDiff 𝕜 m Ψ)
    (hΨ' : ContDiff 𝕜 m Ψ.symm) : (c.extendTrans I Ψ).IsExtendTransChart I m :=
  ⟨c, Ψ, hc, hΨ, hΨ', rfl⟩

/-- The transition map between two charts satisfying `OpenPartialHomeomorph.IsExtendTransChart`
for `C^m` is `C^m`. -/
theorem IsExtendTransChart.contDiffOn_comp_symm {e₁ e₂ : OpenPartialHomeomorph M F}
    (he₁ : e₁.IsExtendTransChart I m) (he₂ : e₂.IsExtendTransChart I m) :
    ContDiffOn 𝕜 m (e₂ ∘ e₁.symm) (e₁.symm ≫ₕ e₂).source := by
  obtain ⟨c₁, Ψ₁, hc₁, -, hΨ₁, rfl⟩ := he₁
  obtain ⟨c₂, Ψ₂, hc₂, hΨ₂, -, rfl⟩ := he₂
  exact contDiffOn_extendTrans_comp_symm I hc₁ hc₂ hΨ₁ hΨ₂

end IsExtendTransChart

end OpenPartialHomeomorph
