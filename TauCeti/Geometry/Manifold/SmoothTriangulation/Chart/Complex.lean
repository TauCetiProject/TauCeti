/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Subcomplex

/-!
# The part of a complex over a coordinate chart

Let `f : |K| → M` be a map from the realization of a simplicial complex into a manifold and let
`φ` be the extended chart at a point `x₀`. The faces of `K` whose closed simplices `f` maps into
the chart source form a subcomplex, which we relabel onto the vertices that `f` maps into the chart
source: `TauCeti.chartComplex I f x₀`, a complex on the vertex set `TauCeti.chartVertices I f x₀`.
It is relabelled into `K` by the inclusion of vertices (`TauCeti.map_chartComplex_le`), and `f`
maps its realization into the chart source. These relabelling lemmas take the inclusion as any map
`e` of vertices with `e = Subtype.val`, so they apply alike to `Function.Embedding.subtype` and to
`OrderEmbedding.subtype` (through `Function.Embedding.coe_subtype` and
`OrderEmbedding.coe_subtype`), the forms in which the simplicial-map and edgewise-subdivision APIs
take a relabelling.

In Whitehead's and Munkres' construction of a smooth triangulation of a manifold, an embedded
complex is modified one coordinate chart at a time. It need not lie in one chart, and the
Euclidean theorems on secant approximation, fitting and extension apply to the part of it lying
over the chart, read in the chart. This file supplies that part.

## Main definitions

* `TauCeti.chartVertices I f x₀`: the vertices of `K` which `f` maps into the chart source.
* `TauCeti.chartComplex I f x₀`: the faces of `K` whose closed simplices `f` maps into the chart
  source, as a complex on `chartVertices I f x₀`.
* `TauCeti.chartMap I f x₀`: on a linearly ordered vertex type, the relabelling of
  `chartComplex I f x₀` into `K` along the order embedding of its vertices.
* `TauCeti.edgewiseChartMap I f x₀ k`: the induced relabelling of the `k`-th edgewise subdivision
  of `chartComplex I f x₀` into that of `K`.

## Main results

* `TauCeti.mem_map_chartComplex_iff`: a face of `K` comes from `chartComplex I f x₀` exactly when
  `f` maps its closed simplex into the chart source.
* `TauCeti.mem_map_chartComplex_of_forall_mem_source`: the same membership stated through the
  closed-simplex inclusion `faceInclusion K σ`.
* `TauCeti.map_chartComplex_le`: `chartComplex I f x₀` is relabelled into `K` by the inclusion of
  vertices.
* `TauCeti.apply_realizationMap_chartComplex_mem_extChartAt_source`: `f` maps the realization of
  `chartComplex I f x₀` into the chart source.
* `TauCeti.chartMap_eq_ofMapLE`, `TauCeti.edgewiseChartMap_eq_ofMapLE`: the relabellings
  `chartMap I f x₀` and `edgewiseChartMap I f x₀ k` as relabellings `ofMapLE`.
* `TauCeti.chartMap_injective`, `TauCeti.realizationMap_chartMap_injective`: the relabelling
  `chartMap I f x₀` is injective on vertices and on realizations.
* `TauCeti.realizationMap_edgewiseChartMap_injective`,
  `TauCeti.mem_range_realizationMap_edgewiseChartMap_iff`,
  `TauCeti.edgewiseSubdivisionRealizationMap_realizationMap_edgewiseChartMap`: the relabelling
  `edgewiseChartMap I f x₀ k` is injective on realizations, its image is described by supports,
  and it lies over `chartMap I f x₀`.
-/

public section

open Set Function AbstractSimplicialComplex
open scoped Manifold

namespace TauCeti

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : AbstractSimplicialComplex ι} {f : Realization K → M} {x₀ : M}

/-- The vertices of `K` which `f` maps into the source of the extended chart at `x₀`. -/
def chartVertices (I : ModelWithCorners ℝ E H) (f : Realization K → M) (x₀ : M) : Set ι :=
  {v | f (vertex K v) ∈ (extChartAt I x₀).source}

/-- A vertex lies in `chartVertices I f x₀` when `f` maps it into the chart source. -/
@[simp]
theorem mem_chartVertices {v : ι} :
    v ∈ chartVertices I f x₀ ↔ f (vertex K v) ∈ (extChartAt I x₀).source :=
  Iff.rfl

/-- The faces of `K` whose closed simplices `f` maps into the source of the extended chart at
`x₀`. -/
private def chartFaces (I : ModelWithCorners ℝ E H) (f : Realization K → M) (x₀ : M) :
    PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ K ∧ ∀ x : Realization K, x.val.support ⊆ σ → f x ∈ (extChartAt I x₀).source}
  isRelLowerSet_faces := by
    rintro σ ⟨hσK, hσs⟩
    exact ⟨(K.isRelLowerSet_faces hσK).1, fun τ hτσ hτ =>
      ⟨(K.isRelLowerSet_faces hσK).2 hτσ hτ, fun x hx => hσs x (hx.trans hτσ)⟩⟩

/-- Unfold `chartFaces`. -/
private theorem mem_chartFaces {σ : Finset ι} :
    σ ∈ chartFaces I f x₀ ↔
      σ ∈ K ∧ ∀ x : Realization K, x.val.support ⊆ σ → f x ∈ (extChartAt I x₀).source :=
  Iff.rfl

/-- **The part of a complex over a chart.** The faces of `K` whose closed simplices `f` maps into
the source of the extended chart at `x₀`, as a complex on the vertices `chartVertices I f x₀`
which `f` maps there. -/
def chartComplex (I : ModelWithCorners ℝ E H) (f : Realization K → M) (x₀ : M) :
    AbstractSimplicialComplex (chartVertices I f x₀) :=
  letI := Classical.decEq ι
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex _
    ((chartFaces I f x₀).restrict (chartVertices I f x₀)) fun v => by
      rw [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_restrict_iff,
        Finset.image_singleton, mem_chartFaces]
      refine ⟨K.singleton_mem v.val, fun x hx => ?_⟩
      rw [(support_nonempty K x).subset_singleton_iff] at hx
      rw [Realization.eq_vertex_of_support_eq K x hx]
      exact v.property

/-- Forgetting singletons, `chartComplex` is the restriction of `chartFaces`. -/
private theorem toPreAbstractSimplicialComplex_chartComplex :
    (chartComplex I f x₀).toPreAbstractSimplicialComplex =
      (chartFaces I f x₀).restrict (chartVertices I f x₀) :=
  (rfl)

/-- A face of `chartComplex` is a face of `K` whose closed simplex `f` maps into the chart source,
after forgetting the vertex-membership proofs. -/
@[simp]
theorem mem_chartComplex [DecidableEq ι] {σ : Finset (chartVertices I f x₀)} :
    σ ∈ chartComplex I f x₀ ↔ σ.image Subtype.val ∈ K ∧
      ∀ x : Realization K, x.val.support ⊆ σ.image Subtype.val →
        f x ∈ (extChartAt I x₀).source := by
  rw [← mem_toPreAbstractSimplicialComplex, toPreAbstractSimplicialComplex_chartComplex,
    PreAbstractSimplicialComplex.mem_restrict_iff, mem_chartFaces]

/-- **Faces over the chart.** A face of `K` comes from `chartComplex I f x₀`, relabelled along a
map `e` of vertices which is the inclusion (such as `Function.Embedding.subtype` or
`OrderEmbedding.subtype`, by `Function.Embedding.coe_subtype` or `OrderEmbedding.coe_subtype`),
exactly when `f` maps its closed simplex into the chart source. -/
@[simp]
theorem mem_map_chartComplex_iff [DecidableEq ι] {e : chartVertices I f x₀ → ι}
    (he : e = Subtype.val) {σ : Finset ι} :
    σ ∈ (chartComplex I f x₀).toPreAbstractSimplicialComplex.map e ↔
      σ ∈ K ∧ ∀ x : Realization K, x.val.support ⊆ σ → f x ∈ (extChartAt I x₀).source := by
  subst he
  rw [toPreAbstractSimplicialComplex_chartComplex,
    PreAbstractSimplicialComplex.mem_map_restrict_iff, mem_chartFaces, and_iff_left_iff_imp]
  rintro ⟨-, hs⟩ v hv
  exact hs _ (by rw [support_vertex, Finset.singleton_subset_iff]; exact hv)

/-- A face of `K` whose closed simplex `f` maps into the chart source comes from
`chartComplex I f x₀`, relabelled along a map `e` of vertices which is the inclusion. -/
theorem mem_map_chartComplex_of_forall_mem_source [DecidableEq ι]
    {e : chartVertices I f x₀ → ι} (he : e = Subtype.val) (σ : SetLike.Face K)
    (hσ : ∀ z : StandardSimplex σ.val, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source) :
    σ.val ∈ (chartComplex I f x₀).toPreAbstractSimplicialComplex.map e :=
  (mem_map_chartComplex_iff he).mpr ⟨σ.property, fun x hx => by
    obtain ⟨w, rfl⟩ := (mem_range_faceInclusion_iff K σ x).mpr hx
    exact hσ w⟩

/-- `chartComplex I f x₀` is relabelled into `K` by the inclusion of vertices, given as any map
`e` of vertices which is the inclusion. -/
theorem map_chartComplex_le [DecidableEq ι] {e : chartVertices I f x₀ → ι}
    (he : e = Subtype.val) :
    (chartComplex I f x₀).toPreAbstractSimplicialComplex.map e ≤
      K.toPreAbstractSimplicialComplex :=
  fun _ hσ => ((mem_map_chartComplex_iff he).mp hσ).1

/-- `f` maps the realization of `chartComplex I f x₀`, relabelled into `K` along a map `e` of
vertices which is the inclusion, into the chart source. -/
theorem apply_realizationMap_chartComplex_mem_extChartAt_source [DecidableEq ι]
    {e : chartVertices I f x₀ → ι} (he : e = Subtype.val)
    (y : Realization (chartComplex I f x₀)) :
    f ((PreAbstractSimplicialComplex.SimplicialMap.ofMapLE e
      (map_chartComplex_le he)).realizationMap y) ∈ (extChartAt I x₀).source := by
  subst he
  refine (mem_chartComplex.mp (support_mem _ y)).2 _ ?_
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE]

variable (I f x₀) in
/-- The relabelling of `chartComplex I f x₀` into `K`, on a linearly ordered vertex type, along the
order embedding of its vertices: the form in which edgewise subdivisions relabel. -/
def chartMap [LinearOrder ι] :
    PreAbstractSimplicialComplex.SimplicialMap
      (chartComplex I f x₀).toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE _
    (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀)))

/-- The relabelling `chartMap I f x₀` is the relabelling `ofMapLE` along the order embedding of
the vertices of `chartComplex I f x₀`. -/
theorem chartMap_eq_ofMapLE [LinearOrder ι] :
    chartMap I f x₀ = PreAbstractSimplicialComplex.SimplicialMap.ofMapLE _
      (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀))) :=
  (rfl)

/-- On vertices, the relabelling `chartMap I f x₀` is the inclusion. -/
@[simp]
theorem coe_chartMap [LinearOrder ι] : ⇑(chartMap I f x₀) = Subtype.val := by
  rw [chartMap, PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE, OrderEmbedding.coe_subtype]

/-- The relabelling `chartMap I f x₀` of `chartComplex I f x₀` into `K` is injective on
vertices. -/
theorem chartMap_injective [LinearOrder ι] : Injective (chartMap I f x₀) := by
  rw [coe_chartMap]
  exact Subtype.val_injective

/-- The relabelling `chartMap I f x₀` is injective on realizations. -/
theorem realizationMap_chartMap_injective [LinearOrder ι] :
    Injective (chartMap I f x₀).realizationMap :=
  (_root_.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_injective_iff _).mpr
    chartMap_injective

/-- `f` maps the realization of `chartComplex I f x₀`, relabelled into `K` by `chartMap I f x₀`,
into the chart source. -/
theorem apply_realizationMap_chartMap_mem_extChartAt_source [LinearOrder ι]
    (y : Realization (chartComplex I f x₀)) :
    f ((chartMap I f x₀).realizationMap y) ∈ (extChartAt I x₀).source :=
  apply_realizationMap_chartComplex_mem_extChartAt_source (OrderEmbedding.coe_subtype _) y

variable (I f x₀) in
/-- The relabelling of the `k`-th edgewise subdivision of `chartComplex I f x₀` into that of `K`,
on a linearly ordered vertex type, induced by the order embedding of the vertices of
`chartComplex I f x₀`. -/
def edgewiseChartMap [LinearOrder ι] (k : ℕ) [DecidableEq (K.EdgewiseVertex k)] :
    PreAbstractSimplicialComplex.SimplicialMap
      ((chartComplex I f x₀).edgewiseSubdivision k).toPreAbstractSimplicialComplex
      (K.edgewiseSubdivision k).toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE _
    (PreAbstractSimplicialComplex.map_edgewiseSubdivision_le
      (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀))))

section edgewiseChartMap

variable [LinearOrder ι] {k : ℕ} [DecidableEq (K.EdgewiseVertex k)]

/-- The relabelling `edgewiseChartMap I f x₀ k` is the relabelling `ofMapLE` along the map of
edgewise vertices induced by the order embedding of the vertices of `chartComplex I f x₀`. -/
theorem edgewiseChartMap_eq_ofMapLE :
    edgewiseChartMap I f x₀ k = PreAbstractSimplicialComplex.SimplicialMap.ofMapLE _
      (PreAbstractSimplicialComplex.map_edgewiseSubdivision_le
        (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀)))) :=
  (rfl)

/-- On vertices, the relabelling `edgewiseChartMap I f x₀ k` relabels the entries of a vertex of
the edgewise subdivision along the inclusion of the vertices of `chartComplex I f x₀`. -/
@[simp]
theorem coe_edgewiseChartMap :
    ⇑(edgewiseChartMap I f x₀ k) = PreAbstractSimplicialComplex.EdgewiseVertex.map
      (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀))) := by
  rw [edgewiseChartMap, PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE]

/-- The relabelling `edgewiseChartMap I f x₀ k` is injective on realizations. -/
theorem realizationMap_edgewiseChartMap_injective :
    Injective (edgewiseChartMap I f x₀ k).realizationMap :=
  TauCeti.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_ofMapLE_injective
    (PreAbstractSimplicialComplex.EdgewiseVertex.map _).injective _

/-- A point of the `k`-th edgewise subdivision of `K` lies over that of `chartComplex I f x₀`
exactly when its support is the image of a face there. -/
theorem mem_range_realizationMap_edgewiseChartMap_iff
    {y : Realization (K.edgewiseSubdivision k)} :
    y ∈ range (edgewiseChartMap I f x₀ k).realizationMap ↔
      y.val.support ∈
        ((chartComplex I f x₀).edgewiseSubdivision k).toPreAbstractSimplicialComplex.map
          (PreAbstractSimplicialComplex.EdgewiseVertex.map
            (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀)))) :=
  TauCeti.PreAbstractSimplicialComplex.SimplicialMap.mem_range_realizationMap_ofMapLE_iff _

/-- The relabelling `edgewiseChartMap I f x₀ k` commutes with the canonical maps of the edgewise
subdivisions onto the realizations: read in `|K|`, it is `chartMap I f x₀`. -/
theorem edgewiseSubdivisionRealizationMap_realizationMap_edgewiseChartMap
    (y : Realization ((chartComplex I f x₀).edgewiseSubdivision k)) :
    edgewiseSubdivisionRealizationMap K k ((edgewiseChartMap I f x₀ k).realizationMap y) =
      (chartMap I f x₀).realizationMap (edgewiseSubdivisionRealizationMap _ k y) :=
  edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE _ y

end edgewiseChartMap

end TauCeti
