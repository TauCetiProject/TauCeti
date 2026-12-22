/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Glue
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Subcomplex

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Geometry.Manifold.SmoothTriangulation.Rectification

/-!
# Making an embedded complex rectilinear in a chart of a manifold

Let `f : |K| → M` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex on a finite vertex
type into a manifold modelled on a finite-dimensional real normed space, and let `φ` be the
extended chart at a point `x₀`. Let `A` be a compact subset of `E` and `U` an open neighbourhood
of `A` inside the chart target. Suppose `K` is fine relative to the chart: every closed simplex
whose image meets `φ⁻¹(U)` is mapped into the chart source. Then for all
sufficiently fine edgewise subdivisions of `K` there is an injective star immersion `G` of the
subdivision into `M`, of class `min n ∞`, which

* is uniformly as close to `f ∘ π` as desired in the chart, where `π` is the canonical map from
  the realization of the subdivision onto `|K|`,
* equals `f ∘ π` wherever `f ∘ π` lands outside `φ⁻¹(U)`, and
* is rectilinear in the chart on every closed simplex of the subdivision whose image meets
  `φ⁻¹(A)`: such a simplex is mapped into the chart source, and read in the chart `G` is the
  combination of its values at the vertices, with the barycentric coordinates as weights.

The complex is not assumed to lie in one chart. Only the part of it near `φ⁻¹(U)` is moved; it
is read in the chart, straightened there by the Euclidean theorem
`TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_injective_and_eq_sum`, and carried
back. This is the step of Munkres' construction of a smooth triangulation of a manifold in which
an embedded complex is made rectilinear in a coordinate chart, before it is fitted together there
with a rectilinear triangulation of more of the manifold.

## Construction

Let `L` be the subcomplex of the faces of `K` whose closed simplices `f` maps into the chart
source, relabelled onto the vertices which `f` maps there. By the fineness hypothesis, every closed
simplex of `K` whose image meets `φ⁻¹(U)` lies in `L`. The Euclidean theorem gives a
perturbation `g` of `φ ∘ f` on the `k`-th edgewise subdivision of `L`, which is the part of the
`k`-th edgewise subdivision of `K` over `|L|`
(`AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE`). Near a
point of a closed simplex of the subdivision of `K` not over `|L|`, the map `φ ∘ f ∘ π` is
outside the closure of the region where `g` moves, so `φ⁻¹ ∘ g` and `f ∘ π` patch together
(`TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_realizationMap_eq`).

## Main results

* `TauCeti.IsStarMImmersion.eventually_exists_isStarMImmersion_and_injective_and_eq_sum`: an
  injective star immersion into a manifold can be made rectilinear in a chart near a compact set,
  on all fine edgewise subdivisions, by a perturbation which is small in the chart and equals
  `f ∘ π` wherever `f ∘ π` lands outside a prescribed open set of the chart.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together embedded complexes in coordinate charts).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function Filter Metric Topology AbstractSimplicialComplex TauCeti.SetLike
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (mem_range_realizationMap_ofMapLE_iff
  realizationMap_ofMapLE_faceInclusion_comap realizationMap_ofMapLE_injective)
open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type*} [LinearOrder ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} {K : AbstractSimplicialComplex ι} {f : Realization K → M} {x₀ : M}
  {U : Set E} {k : ℕ}

namespace ChartRectification

/-- The vertices of `K` which `f` maps into the source of the extended chart at `x₀`. -/
private def chartVertices (I : ModelWithCorners ℝ E H) (f : Realization K → M) (x₀ : M) :
    Set ι :=
  {v | f (vertex K v) ∈ (extChartAt I x₀).source}

/-- The faces of `K` whose closed simplices `f` maps into the source of the extended chart at
`x₀`. -/
private def chartFaces (I : ModelWithCorners ℝ E H) (f : Realization K → M) (x₀ : M) :
    PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ K ∧ ∀ x : Realization K, x.val.support ⊆ σ → f x ∈ (extChartAt I x₀).source}
  isRelLowerSet_faces := by
    rintro σ ⟨hσK, hσs⟩
    exact ⟨(K.isRelLowerSet_faces hσK).1, fun τ hτσ hτ =>
      ⟨(K.isRelLowerSet_faces hσK).2 hτσ hτ, fun x hx => hσs x (hx.trans hτσ)⟩⟩

omit [LinearOrder ι] in
/-- Unfold `chartFaces`. -/
private theorem mem_chartFaces {σ : Finset ι} :
    σ ∈ chartFaces I f x₀ ↔
      σ ∈ K ∧ ∀ x : Realization K, x.val.support ⊆ σ → f x ∈ (extChartAt I x₀).source :=
  Iff.rfl

/-- The subcomplex `chartFaces` of `K`, restricted to the vertex set `chartVertices`. -/
private def chartComplex (I : ModelWithCorners ℝ E H) (f : Realization K → M) (x₀ : M) :
    AbstractSimplicialComplex (chartVertices I f x₀) :=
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

/-- A face of `chartComplex` is a face of `chartFaces` after forgetting the vertex-membership
proofs. -/
private theorem mem_chartComplex {σ : Finset (chartVertices I f x₀)} :
    σ ∈ chartComplex I f x₀ ↔ σ.image Subtype.val ∈ chartFaces I f x₀ := by
  rw [← mem_toPreAbstractSimplicialComplex, toPreAbstractSimplicialComplex_chartComplex,
    PreAbstractSimplicialComplex.mem_restrict_iff]

/-- A face of `K` comes from `chartComplex` exactly when `f` maps its closed simplex into the chart
source and its vertices are in `chartVertices`. -/
private theorem mem_map_chartComplex_iff {σ : Finset ι} :
    σ ∈ (chartComplex I f x₀).toPreAbstractSimplicialComplex.map
        (OrderEmbedding.subtype (· ∈ chartVertices I f x₀)) ↔
      σ ∈ chartFaces I f x₀ ∧ (σ : Set ι) ⊆ chartVertices I f x₀ := by
  rw [OrderEmbedding.coe_subtype, toPreAbstractSimplicialComplex_chartComplex,
    PreAbstractSimplicialComplex.mem_map_restrict_iff]

/-- `chartComplex` is relabelled into `K` by the inclusion of vertices. -/
private theorem map_chartComplex_le :
    (chartComplex I f x₀).toPreAbstractSimplicialComplex.map
        (OrderEmbedding.subtype (· ∈ chartVertices I f x₀)) ≤
      K.toPreAbstractSimplicialComplex :=
  fun _ hσ => (mem_chartFaces.mp (mem_map_chartComplex_iff.mp hσ).1).1

/-- A face of `K` whose closed simplex `f` maps into the chart source comes from
`chartComplex`. -/
private theorem mem_map_chartComplex {σ : Finset ι} (hσ : σ ∈ K)
    (hs : ∀ x : Realization K, x.val.support ⊆ σ → f x ∈ (extChartAt I x₀).source) :
    σ ∈ (chartComplex I f x₀).toPreAbstractSimplicialComplex.map
      (OrderEmbedding.subtype (· ∈ chartVertices I f x₀)) :=
  mem_map_chartComplex_iff.mpr ⟨mem_chartFaces.mpr ⟨hσ, hs⟩, fun v hv =>
    hs _ (by rw [support_vertex, Finset.singleton_subset_iff]; exact hv)⟩

/-- The relabelling of `chartComplex` into `K`. -/
private def chartMap (I : ModelWithCorners ℝ E H) (f : Realization K → M) (x₀ : M) :
    PreAbstractSimplicialComplex.SimplicialMap
      (chartComplex I f x₀).toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE _ map_chartComplex_le

private theorem coe_chartMap : ⇑(chartMap I f x₀) = Subtype.val := by
  rw [chartMap, PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE,
    OrderEmbedding.coe_subtype]

private theorem injective_chartMap : Injective (chartMap I f x₀) := by
  rw [coe_chartMap]
  exact Subtype.val_injective

/-- `f` maps the realization of `chartComplex` into the chart source. -/
private theorem range_subset_source :
    range (f ∘ (chartMap I f x₀).realizationMap) ⊆ (extChartAt I x₀).source := by
  rintro _ ⟨y, rfl⟩
  refine (mem_chartFaces.mp (mem_chartComplex.mp (support_mem _ y))).2 _ ?_
  rw [PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap (chartMap I f x₀) y,
    coe_chartMap]

variable [DecidableEq (K.EdgewiseVertex k)]

/-- **Fineness.** A closed simplex of the edgewise subdivision of `K` whose image under `f ∘ π`
meets `φ⁻¹(U)` lies over `chartComplex`. -/
private theorem mem_map_of_mem_preimage
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    (ρ : Face (K.edgewiseSubdivision k))
    (hρ : ∃ z, f (edgewiseSubdivisionRealizationMap K k (faceInclusion _ ρ z)) ∈
      (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) :
    ρ.val ∈ ((chartComplex I f x₀).edgewiseSubdivision k).toPreAbstractSimplicialComplex.map
      (PreAbstractSimplicialComplex.EdgewiseVertex.map (k := k)
        (map_chartComplex_le (I := I) (f := f) (x₀ := x₀))) := by
  refine (PreAbstractSimplicialComplex.mem_map_edgewiseSubdivision_iff _).mpr ⟨ρ.property, ?_⟩
  -- The entries of `ρ` span a face `σ` of `K` whose image meets `φ⁻¹(U)`.
  let σ : Face K := ⟨_, PreAbstractSimplicialComplex.biUnion_image_mem_of_mem_edgewiseSubdivision
    ρ.property⟩
  have hρσ : ∀ u ∈ ρ.val, ∀ l, u.val l ∈ σ.val := fun u hu l =>
    Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  obtain ⟨z, hz⟩ := hρ
  rw [show edgewiseSubdivisionRealizationMap K k (faceInclusion _ ρ z) =
      faceInclusion K σ (edgewiseSubdivisionFaceMap hρσ z) from
    congrFun (edgewiseSubdivisionRealizationMap_comp_faceInclusion ρ σ hρσ) z] at hz
  refine mem_map_chartComplex σ.property fun x hx => ?_
  obtain ⟨w, rfl⟩ := (mem_range_faceInclusion_iff K σ x).mpr hx
  exact hfine σ ⟨_, hz⟩ ⟨w, rfl⟩

/-- A point of the edgewise subdivision of `K` which `f ∘ π` sends into `φ⁻¹(U)` lies in the
image of the edgewise subdivision of `chartComplex`. -/
private theorem mem_range_of_mem_preimage
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    (q : Realization (K.edgewiseSubdivision k))
    (hq : f (edgewiseSubdivisionRealizationMap K k q) ∈
      (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) :
    q ∈ range (PreAbstractSimplicialComplex.SimplicialMap.ofMapLE _
      (PreAbstractSimplicialComplex.map_edgewiseSubdivision_le (k := k)
        (map_chartComplex_le (I := I) (f := f) (x₀ := x₀)))).realizationMap := by
  rw [mem_range_realizationMap_ofMapLE_iff]
  obtain ⟨z, hz⟩ := mem_range_faceInclusion_carrier _ q
  have := mem_map_of_mem_preimage hfine (carrier _ q) ⟨z, by rwa [hz]⟩
  rwa [carrier_val] at this

/-- **Rectilinearity along a relabelling.** Let `L` be relabelled into `K` along an injective
vertex map `e`, and let `G` be `φ.symm ∘ g` on the image of the realization of `L`, for a map `g`
into the target of a partial equivalence `φ`. If `g` is linear in barycentric coordinates on the
closed simplex of a face `ρ` of `L`, then `G` maps the closed simplex of its image into the source
of `φ`, and `φ ∘ G` is linear in barycentric coordinates there. -/
private theorem source_and_eq_sum_of_eq_sum {α β X : Type*} [DecidableEq β]
    {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β} {e : α ↪ β}
    (he : L.toPreAbstractSimplicialComplex.map e ≤ K.toPreAbstractSimplicialComplex)
    {φ : PartialEquiv X E} {g : Realization L → E} {G : Realization K → X}
    (hgt : ∀ y, g y ∈ φ.target)
    (hGe : ∀ y, G ((PreAbstractSimplicialComplex.SimplicialMap.ofMapLE e he).realizationMap y) =
      φ.symm (g y))
    {ρ : Finset α} (hρ : ρ ∈ L)
    (hlin : ∀ x : StandardSimplex ρ,
      g (faceInclusion L ⟨ρ, hρ⟩ x) = ∑ a : ρ, x.val a • g (vertex L a))
    (hρK : ρ.image e ∈ K) (z : StandardSimplex (ρ.image e)) :
    G (faceInclusion K ⟨ρ.image e, hρK⟩ z) ∈ φ.source ∧
      φ (G (faceInclusion K ⟨ρ.image e, hρK⟩ z)) =
        ∑ a : ρ.image e, z.val a • φ (G (vertex K a)) := by
  rw [← realizationMap_ofMapLE_faceInclusion_comap he hρ z, hGe]
  refine ⟨φ.map_target (hgt _), ?_⟩
  rw [φ.right_inv (hgt _), hlin]
  -- Reindex the sum along the relabelling `e`.
  have hv (a : α) : φ (G (vertex K (e a))) = g (vertex L a) := by
    have := PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex
      (PreAbstractSimplicialComplex.SimplicialMap.ofMapLE e he) a
    rw [PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE] at this
    rw [← this, hGe, φ.right_inv (hgt _)]
  rw [Finset.sum_coe_sort (ρ.image e) fun a => z.val a • φ (G (vertex K a)),
    Finset.sum_image fun a _ a' _ haa' => e.injective haa',
    ← Finset.sum_coe_sort ρ fun a => z.val (e a) • φ (G (vertex K (e a)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hv, StandardSimplex.comap_val, Finsupp.comapDomain_apply]

end ChartRectification

open ChartRectification in
/-- **Making an embedded complex rectilinear in a chart.** Let `f` be an injective `Cⁿ` star
immersion, `1 ≤ n`, of a complex `K` on a finite vertex type into a `Cⁿ` manifold modelled on a
finite-dimensional real normed space, and let `φ` be the extended chart at `x₀`. Let `A` be a
compact set and `U` an open neighbourhood of `A` contained in the chart target, and suppose that
every closed simplex of `K` whose image meets `φ⁻¹(U)` is mapped into the chart source. Let
`ε > 0`. For all sufficiently large `k`, the `k`-th edgewise subdivision of `K`
has an injective star immersion `G` into `M` of class `min n ∞` with the following properties,
where `π` is the canonical map onto `|K|`:

* at every point which `f ∘ π` sends into the chart source, `G` lands in the chart source, within
  `ε` of `f ∘ π` read in the chart;
* `G` agrees with `f ∘ π` at every point that `f ∘ π` sends outside `φ⁻¹(U)`;
* on every closed simplex of the subdivision whose image under `G` meets `φ⁻¹(A)`, `G` lands in
  the chart source and, read in the chart, is linear in barycentric coordinates: it is the
  combination of the values of `φ ∘ G` at the vertices of the simplex, with the barycentric
  coordinates as weights. -/
theorem IsStarMImmersion.eventually_exists_isStarMImmersion_and_injective_and_eq_sum [Finite ι]
    [FiniteDimensional ℝ E] [IsManifold I n M] (h : IsStarMImmersion I n f)
    (hn : 1 ≤ n) (hf : Injective f) {A : Set E} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ⊆ U) (hUt : U ⊆ (extChartAt I x₀).target)
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ G : Realization (K.edgewiseSubdivision k) → M,
      IsStarMImmersion I (min n ∞) G ∧ Injective G ∧
      (∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∈ (extChartAt I x₀).source →
        G x ∈ (extChartAt I x₀).source ∧
          ‖extChartAt I x₀ (G x) - extChartAt I x₀ (f (edgewiseSubdivisionRealizationMap K k x))‖ <
            ε) ∧
      (∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∉
          (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U →
        G x = f (edgewiseSubdivisionRealizationMap K k x)) ∧
      ∀ ρ : Face (K.edgewiseSubdivision k),
        (∃ z, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' A) →
        ∀ z : StandardSimplex ρ.val, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∧
          extChartAt I x₀ (G (faceInclusion _ ρ z)) =
            ∑ a : ρ.val, z.val a • extChartAt I x₀ (G (vertex _ a)) := by
  set φ := extChartAt I x₀
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold I (min n ∞) M := IsManifold.of_le (min_le_left _ _)
  -- Read `f` in the chart on the subcomplex `chartComplex` which it maps into the chart source.
  set j₀ := (chartMap I f x₀).realizationMap
  have hsrc : range (f ∘ j₀) ⊆ φ.source := range_subset_source
  set F₀ := φ ∘ f ∘ j₀
  have hF₀s : IsStarImmersion n F₀ :=
    (h.comp_realizationMap_of_injective _ injective_chartMap).isStarImmersion_extChartAt_comp
      hsrc
  have hj₀ : Injective j₀ :=
    (_root_.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_injective_iff _).mpr
      injective_chartMap
  have hF₀i : Injective F₀ := fun y y' hyy' =>
    hj₀ (hf (φ.injOn (hsrc ⟨y, rfl⟩) (hsrc ⟨y', rfl⟩) hyy'))
  -- The Euclidean perturbation moves only points within `δ / 2` of `A`, by less than `δ / 2`.
  obtain ⟨δ, hδ, hδU⟩ := hA.exists_cthickening_subset_open hU hAU
  have hnear {w w' : E} (hw : w ∈ thickening (δ / 2) A) (hww' : dist w' w < δ / 2) : w' ∈ U := by
    refine hδU (thickening_subset_cthickening _ _ ?_)
    have := thickening_thickening_subset (δ / 2) (δ / 2) A
      (mem_thickening_iff.mpr ⟨w, hw, hww'⟩)
    rwa [add_halves] at this
  have hcl : closure (thickening (δ / 2) A) ⊆ U :=
    (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_mono (half_le_self hδ.le) A).trans hδU)
  filter_upwards [hF₀s.eventually_exists_isStarImmersion_and_injective_and_eq_sum hn hF₀i hA
    isOpen_thickening (self_subset_thickening (half_pos hδ) A) (lt_min (half_pos hδ) hε)]
    with k ⟨g, hg, hgi, hclose, hout, hlin⟩
  set π := edgewiseSubdivisionRealizationMap K k
  set π₀ := edgewiseSubdivisionRealizationMap (chartComplex I f x₀) k
  have hle := PreAbstractSimplicialComplex.map_edgewiseSubdivision_le (k := k)
    (map_chartComplex_le (I := I) (f := f) (x₀ := x₀))
  set ψ := PreAbstractSimplicialComplex.SimplicialMap.ofMapLE _ hle
  have hψj : Injective ψ.realizationMap :=
    realizationMap_ofMapLE_injective
      (PreAbstractSimplicialComplex.EdgewiseVertex.map _).injective hle
  have hπψ (y) : π (ψ.realizationMap y) = j₀ (π₀ y) :=
    edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE _ y
  have hfψ (y) : f (π (ψ.realizationMap y)) ∈ φ.source := hπψ y ▸ hsrc ⟨π₀ y, rfl⟩
  have hφψ (y) : φ (f (π (ψ.realizationMap y))) = F₀ (π₀ y) := by rw [hπψ]; rfl
  -- The perturbation `g` stays in the chart target.
  have hgt (y) : g y ∈ φ.target := by
    by_cases hy : F₀ (π₀ y) ∈ thickening (δ / 2) A
    · exact hUt (hnear hy ((dist_eq_norm _ _).trans_lt
        ((hclose y).trans_le (min_le_left _ _))))
    · rw [hout y hy]
      exact φ.map_source (hsrc ⟨π₀ y, rfl⟩)
  -- Where `g` is not moved, `φ⁻¹ ∘ g` is `f ∘ π`.
  have hfix (y) (hy : F₀ (π₀ y) ∉ thickening (δ / 2) A) :
      φ.symm (g y) = f (π (ψ.realizationMap y)) := by
    rw [hout y hy, ← hφψ, φ.left_inv (hfψ y)]
  -- Patch `φ⁻¹ ∘ g` into `f ∘ π`.
  have hgM : IsStarMImmersion I (min n ∞) (φ.symm ∘ g) :=
    hg.isStarMImmersion_extChartAt_symm_comp (range_subset_iff.mpr hgt)
  have hfπ : IsStarMImmersion I (min n ∞) (f ∘ π) :=
    (h.comp_edgewiseSubdivisionRealizationMap k).of_le (min_le_left _ _)
  obtain ⟨G, hG, hGψ, hGout⟩ := hfπ.exists_isStarMImmersion_comp_realizationMap_eq hle hgM
    fun y ⟨σ, hσ, z, hz⟩ => by
      -- Near `y`, the map `φ ∘ f ∘ π` stays outside the closed region where `g` moves.
      have hyU : F₀ (π₀ y) ∉ closure (thickening (δ / 2) A) := fun hyA => hσ (by
        refine mem_map_of_mem_preimage hfine σ ⟨z, ?_⟩
        rw [hz]
        refine ⟨hfψ y, ?_⟩
        rw [mem_preimage, hφψ]
        exact hcl hyA)
      have hopen : IsOpen {y' | F₀ (π₀ y') ∉ closure (thickening (δ / 2) A)} :=
        isClosed_closure.isOpen_compl.preimage
          (hF₀s.continuous.comp continuous_edgewiseSubdivisionRealizationMap)
      filter_upwards [hopen.mem_nhds hyU] with y' hy'
      exact hfix y' fun h' => hy' (subset_closure h')
  have hGψ' (y) : G (ψ.realizationMap y) = φ.symm (g y) := congrFun hGψ y
  -- A point which `f ∘ π` sends into `φ⁻¹(U)` lies over `chartComplex`, so `φ⁻¹ ∘ g` never takes
  -- a value of `f ∘ π` off it.
  have hrange (q) (hq : f (π q) ∈ φ.source ∩ φ ⁻¹' U) : q ∈ range ψ.realizationMap :=
    mem_range_of_mem_preimage hfine q hq
  have hsep (y q) (hq : q ∉ range ψ.realizationMap) : φ.symm (g y) ≠ f (π q) := by
    intro hyq
    by_cases hy : F₀ (π₀ y) ∈ thickening (δ / 2) A
    · have hgU : g y ∈ U := hnear hy ((dist_eq_norm _ _).trans_lt
        ((hclose y).trans_le (min_le_left _ _)))
      refine hq (hrange q ⟨hyq ▸ φ.map_target (hUt hgU), ?_⟩)
      rw [mem_preimage, ← hyq, φ.right_inv (hUt hgU)]
      exact hgU
    · rw [hfix y hy] at hyq
      exact hq ⟨y, edgewiseSubdivisionRealizationMap_injective (hf hyq)⟩
  refine ⟨G, hG, ?_, fun x hx => ?_, fun x hx => ?_, fun ρ hρ => ?_⟩
  · -- Injectivity: compare the two pieces, the image of `ψ` and its complement.
    rw [← injOn_univ, ← union_compl_self (range ψ.realizationMap)]
    refine (injOn_union disjoint_compl_right).mpr ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ hyy'
      rw [hGψ', hGψ'] at hyy'
      exact congrArg _ (hgi (φ.symm.injOn (hgt y) (hgt y') hyy'))
    · intro p hp q hq hpq
      rw [hGout p hp, hGout q hq] at hpq
      exact edgewiseSubdivisionRealizationMap_injective (hf hpq)
    · rintro _ ⟨y, rfl⟩ q hq
      rw [hGψ', hGout q hq]
      exact hsep y q hq
  · -- Closeness in the chart.
    by_cases hxψ : x ∈ range ψ.realizationMap
    · obtain ⟨y, rfl⟩ := hxψ
      rw [hGψ', φ.right_inv (hgt y), hφψ]
      exact ⟨φ.map_target (hgt y), (hclose y).trans_le (min_le_right _ _)⟩
    · rw [hGout x hxψ, comp_apply, sub_self, norm_zero]
      exact ⟨hx, hε⟩
  · -- Agreement outside `φ⁻¹(U)`.
    by_cases hxψ : x ∈ range ψ.realizationMap
    · obtain ⟨y, rfl⟩ := hxψ
      rw [hGψ']
      refine hfix y fun hy => hx ⟨hfψ y, ?_⟩
      rw [mem_preimage, hφψ]
      exact hcl (subset_closure hy)
    · exact hGout x hxψ
  · -- Rectilinearity on closed simplices meeting `φ⁻¹(A)`: such a simplex lies over the
    -- subdivision of `chartComplex`, where `G` is `φ⁻¹ ∘ g` and `g` is rectilinear.
    obtain ⟨z₀, hz₀s, hz₀A⟩ := hρ
    have hz₀ : faceInclusion _ ρ z₀ ∈ range ψ.realizationMap := by
      by_contra hn
      rw [hGout _ hn] at hz₀s hz₀A
      exact hn (hrange _ ⟨hz₀s, hAU hz₀A⟩)
    obtain ⟨y₀, hy₀⟩ := hz₀
    rw [← hy₀, hGψ', mem_preimage, φ.right_inv (hgt y₀)] at hz₀A
    have hmem := mem_map_of_mem_preimage hfine ρ ⟨z₀, by
      rw [← hy₀]
      refine ⟨hfψ y₀, ?_⟩
      rw [mem_preimage, hφψ]
      refine hcl (subset_closure (mem_thickening_iff.mpr ⟨g y₀, hz₀A, ?_⟩))
      rw [dist_comm, dist_eq_norm]
      exact (hclose y₀).trans_le (min_le_left _ _)⟩
    obtain ⟨ρv, hρK⟩ := ρ
    obtain ⟨ρ', hρ', rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hmem
    have hρ'z₀ := realizationMap_ofMapLE_faceInclusion_comap hle hρ' z₀
    have hlin' := hlin ⟨ρ', hρ'⟩ ⟨StandardSimplex.comap z₀, by
      rw [hψj (hρ'z₀.trans hy₀.symm)]
      exact hz₀A⟩
    exact source_and_eq_sum_of_eq_sum hle hgt hGψ' hρ' hlin' hρK

end TauCeti
