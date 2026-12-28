/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Complex
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Glue
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Subcomplex

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Geometry.Manifold.SmoothTriangulation.Rectification

/-!
# Making an embedded complex rectilinear in a chart of a manifold

Let `f : |K| → M` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex on a finite vertex
type into a manifold modelled on a finite-dimensional real normed space, and let `φ` be the
extended chart at a point `x₀`. Let `A` be a compact subset of `E` and `U` an open neighbourhood
of `A` whose points in the range of the model lie in the chart target. Suppose `K` is fine
relative to the chart: every closed simplex whose image meets `φ⁻¹(U)` is mapped into the chart
source. Then for all sufficiently fine edgewise subdivisions of `K` there is an injective star
immersion `G` of the subdivision into `M`, of class `min n ∞`, which

* is uniformly as close to `f ∘ π` as desired in the chart, where `π` is the canonical map from
  the realization of the subdivision onto `|K|`,
* equals `f ∘ π` wherever `f ∘ π` lands outside `φ⁻¹(U)`,
* is rectilinear in the chart on every closed simplex of the subdivision whose image meets
  `φ⁻¹(A)`: such a simplex is mapped into the chart source, and read in the chart `G` is the
  combination of its values at the vertices, with the barycentric coordinates as weights, and
* keeps every set `T ⊆ M` which the chart reads as a convex set, provided `f` meets `T` near
  `φ⁻¹(U)` in whole closed simplices.

The complex is not assumed to lie in one chart. Only the part of it near `φ⁻¹(U)` is moved; it
is read in the chart, straightened there by the Euclidean theorem
`TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_injective_and_eq_sum`, and carried
back. This is the step of Munkres' construction of a smooth triangulation of a manifold in which
an embedded complex is made rectilinear in a coordinate chart, before it is fitted together there
with a rectilinear triangulation of more of the manifold.

## Boundary charts

At a boundary point of a manifold modelled on a closed half-space `{y | c ≤ ℓ y}`, as Mathlib's
`𝓡∂ n`, the chart target is open only relative to the range of the model, so `U` is asked to lie
in the target only there. The Euclidean perturbation stays in the range of the model, which is
convex, so it stays in the target. Every chart reads the boundary `I.boundary M` as the hyperplane
`ℓ = c` (`ModelWithCorners.mem_boundary_iff_extChartAt_eq_of_range_eq`), a convex set. So if `f`
sends the closed carrier simplex of every point it maps to the boundary near `φ⁻¹(U)` into the
boundary, then `G` maps every point that `f ∘ π` sends to the boundary to the boundary. This is the
hypothesis under which a perturbation keeps covering at the boundary
(`TauCeti.exists_pos_forall_subset_interior_range_of_range_eq`). If moreover `f` sends a point of
the chart source to the boundary exactly when it sends every vertex of its carrier there, then `G`
meets the boundary exactly where `f ∘ π` does. The condition on `f` is what the
secant maps need: the edge `t ↦ (t, t ^ 2)`, `-1 ≤ t ≤ 1`, meets the boundary of the upper
half-plane only at its midpoint, and its secant map is the segment at height `1`.

## Construction

Let `L` be the subcomplex of the faces of `K` whose closed simplices `f` maps into the chart
source, relabelled onto the vertices which `f` maps there (`TauCeti.chartComplex`). By the
fineness hypothesis, every closed simplex of `K` whose image meets `φ⁻¹(U)` lies in `L`. The
Euclidean theorem gives a perturbation `g` of `φ ∘ f` on the `k`-th edgewise subdivision of `L`,
which is the part of the `k`-th edgewise subdivision of `K` over `|L|`
(`AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE`). Near a
point of a closed simplex of the subdivision of `K` not over `|L|`, the map `φ ∘ f ∘ π` is
outside the closure of the region where `g` moves, so `φ⁻¹ ∘ g` and `f ∘ π` patch together
(`TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_realizationMap_eq`).

## Main results

* `TauCeti.IsStarMImmersion.eventually_exists_isStarMImmersion_and_injective_and_eq_sum`: an
  injective star immersion into a manifold can be made rectilinear in a chart near a compact set,
  on all fine edgewise subdivisions, by a perturbation which is small in the chart, equals
  `f ∘ π` wherever `f ∘ π` lands outside a prescribed open set of the chart, and keeps the sets
  read as convex sets in the chart, such as the boundary, that `f` meets in whole closed simplices.
  It meets the boundary exactly where `f ∘ π` does when `f` meets it in a full subcomplex. The
  chart may be a boundary chart.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together embedded complexes in coordinate charts).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function Filter Metric Topology AbstractSimplicialComplex TauCeti.SetLike
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (mem_range_realizationMap_ofMapLE_iff
  realizationMap_ofMapLE_faceInclusion_comap realizationMap_ofMapLE_injective
  support_realizationMap)
open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type*} [LinearOrder ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} {K : AbstractSimplicialComplex ι} {f : Realization K → M} {x₀ : M}
  {U : Set E} {k : ℕ}

namespace ChartRectification

/-- The relabelling of `chartComplex` into `K`, along the order embedding of its vertices, the
form in which edgewise subdivisions relabel. -/
private def chartMap (I : ModelWithCorners ℝ E H) (f : Realization K → M) (x₀ : M) :
    PreAbstractSimplicialComplex.SimplicialMap
      (chartComplex I f x₀).toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE _
    (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀)))

private theorem injective_chartMap : Injective (chartMap I f x₀) := by
  rw [chartMap, PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE,
    OrderEmbedding.coe_subtype]
  exact Subtype.val_injective

/-- **Carrier simplices in the chart.** Let the chart read a set `T` on its source as a set `S`,
and let `f` send the closed carrier simplex of every point which it maps into `T ∩ φ⁻¹(U)` into
`T`. Then `f`, read in the chart on `chartComplex`, sends the closed carrier simplex of every
point which it maps into `S ∩ U` into `S`. -/
private theorem extChartAt_mem_of_support_subset {T : Set M} {S : Set E}
    (hTS : ∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S)
    (hfT : ∀ x x' : Realization K,
      f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → f x ∈ T →
        x'.val.support ⊆ x.val.support → f x' ∈ T)
    {z z' : Realization (chartComplex I f x₀)}
    (hzU : extChartAt I x₀ (f ((chartMap I f x₀).realizationMap z)) ∈ U)
    (hzS : extChartAt I x₀ (f ((chartMap I f x₀).realizationMap z)) ∈ S)
    (hzz' : z'.val.support ⊆ z.val.support) :
    extChartAt I x₀ (f ((chartMap I f x₀).realizationMap z')) ∈ S := by
  have hsrc (y : Realization (chartComplex I f x₀)) :
      f ((chartMap I f x₀).realizationMap y) ∈ (extChartAt I x₀).source :=
    apply_realizationMap_chartComplex_mem_extChartAt_source (OrderEmbedding.coe_subtype _) y
  refine (hTS _ (hsrc z')).mp (hfT _ _ ⟨hsrc z, hzU⟩ ((hTS _ (hsrc z)).mpr hzS) ?_)
  rw [support_realizationMap, support_realizationMap]
  exact Finset.image_subset_image hzz'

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
        (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀)))) := by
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
  refine (mem_map_chartComplex_iff (OrderEmbedding.coe_subtype _)).mpr
    ⟨σ.property, fun x hx => ?_⟩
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
      (PreAbstractSimplicialComplex.map_edgewiseSubdivision_le (k := k) (map_chartComplex_le
        (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀))))).realizationMap := by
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
  rw [StandardSimplex.sum_image_smul_eq_sum_comap_smul z fun b => φ (G (vertex K b))]
  simp only [hv]

end ChartRectification

open ChartRectification in
/-- **Making an embedded complex rectilinear in a chart.** Let `f` be an injective `Cⁿ` star
immersion, `1 ≤ n`, of a complex `K` on a finite vertex type into a `Cⁿ` manifold modelled on a
finite-dimensional real normed space, and let `φ` be the extended chart at `x₀`. Let `A` be a
compact set and `U` an open neighbourhood of `A` whose points in the range of the model lie in
the chart target, and suppose that every closed simplex of `K` whose image meets `φ⁻¹(U)` is
mapped into the chart source. Let `ε > 0`. For all sufficiently large `k`, the `k`-th edgewise
subdivision of `K` has an injective star immersion `G` into `M` of class `min n ∞` with the
following properties, where `π` is the canonical map onto `|K|`:

* at every point which `f ∘ π` sends into the chart source, `G` lands in the chart source, within
  `ε` of `f ∘ π` read in the chart;
* `G` agrees with `f ∘ π` at every point that `f ∘ π` sends outside `φ⁻¹(U)`;
* on every closed simplex of the subdivision whose image under `G` meets `φ⁻¹(A)`, `G` lands in
  the chart source and, read in the chart, is linear in barycentric coordinates: it is the
  combination of the values of `φ ∘ G` at the vertices of the simplex, with the barycentric
  coordinates as weights;
* `G` keeps every set `T` which the chart reads as a convex set `S`, on its source, as soon as
  `f` sends the closed carrier simplex of each point which it maps into `T ∩ φ⁻¹(U)` into `T`
  (every point whose barycentric support lies in the support of that point): it maps every point
  that `f ∘ π` sends into `T` into `T`.

* `G` meets a set `T`, which the chart reads as the hyperplane `ℓ = c` bounding a half-space
  containing the chart target, exactly where `f ∘ π` does, as soon as `f` meets `T`, at the points
  it sends into the chart source, exactly at those all of whose carrier vertices it sends into `T`.

For a model with range a closed half-space `{y | c ≤ ℓ y}` and `ℓ ≠ 0`, the boundary
`I.boundary M` is such a set, with `S` the hyperplane `ℓ = c`
(`ModelWithCorners.mem_boundary_iff_extChartAt_eq_of_range_eq`). -/
theorem IsStarMImmersion.eventually_exists_isStarMImmersion_and_injective_and_eq_sum [Finite ι]
    [FiniteDimensional ℝ E] [IsManifold I n M] (h : IsStarMImmersion I n f)
    (hn : 1 ≤ n) (hf : Injective f) {A : Set E} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ⊆ U) (hUt : U ∩ range I ⊆ (extChartAt I x₀).target)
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
      (∀ ρ : Face (K.edgewiseSubdivision k),
        (∃ z, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' A) →
        ∀ z : StandardSimplex ρ.val, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∧
          extChartAt I x₀ (G (faceInclusion _ ρ z)) =
            ∑ a : ρ.val, z.val a • extChartAt I x₀ (G (vertex _ a))) ∧
      (∀ (T : Set M) (S : Set E), Convex ℝ S →
        (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S) →
        (∀ x x' : Realization K,
          f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → f x ∈ T →
            x'.val.support ⊆ x.val.support → f x' ∈ T) →
        ∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∈ T → G x ∈ T) ∧
      ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
        (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) →
        (∀ x, f x ∈ (extChartAt I x₀).source →
          (f x ∈ T ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ T)) →
        ∀ x, G x ∈ T ↔ f (edgewiseSubdivisionRealizationMap K k x) ∈ T := by
  set φ := extChartAt I x₀
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold I (min n ∞) M := IsManifold.of_le (min_le_left _ _)
  -- Read `f` in the chart on the subcomplex `chartComplex` which it maps into the chart source.
  set j₀ := (chartMap I f x₀).realizationMap
  have hsrc : range (f ∘ j₀) ⊆ φ.source := by
    rintro _ ⟨y, rfl⟩
    exact apply_realizationMap_chartComplex_mem_extChartAt_source (OrderEmbedding.coe_subtype _) y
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
    with k ⟨g, hg, hgi, hclose, hout, hlin, hconv, hhyp⟩
  set π := edgewiseSubdivisionRealizationMap K k
  set π₀ := edgewiseSubdivisionRealizationMap (chartComplex I f x₀) k
  have hle := PreAbstractSimplicialComplex.map_edgewiseSubdivision_le (k := k)
    (map_chartComplex_le (OrderEmbedding.coe_subtype (· ∈ chartVertices I f x₀)))
  set ψ := PreAbstractSimplicialComplex.SimplicialMap.ofMapLE _ hle
  have hψj : Injective ψ.realizationMap :=
    realizationMap_ofMapLE_injective
      (PreAbstractSimplicialComplex.EdgewiseVertex.map _).injective hle
  have hπψ (y) : π (ψ.realizationMap y) = j₀ (π₀ y) :=
    edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE _ y
  have hfψ (y) : f (π (ψ.realizationMap y)) ∈ φ.source := hπψ y ▸ hsrc ⟨π₀ y, rfl⟩
  have hφψ (y) : φ (f (π (ψ.realizationMap y))) = F₀ (π₀ y) := by rw [hπψ]; rfl
  -- The perturbation `g` stays in the range of the model, which is convex, and so in the chart
  -- target.
  have hF₀I (z) : F₀ z ∈ range I :=
    extChartAt_target_subset_range x₀ (φ.map_source (hsrc ⟨z, rfl⟩))
  have hgI (y) : g y ∈ range I :=
    hconv _ I.convex_range (fun _ z' _ _ _ => hF₀I z') y (hF₀I _)
  have hgt (y) : g y ∈ φ.target := by
    by_cases hy : F₀ (π₀ y) ∈ thickening (δ / 2) A
    · exact hUt ⟨hnear hy ((dist_eq_norm _ _).trans_lt
        ((hclose y).trans_le (min_le_left _ _))), hgI y⟩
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
      refine hq (hrange q ⟨hyq ▸ φ.map_target (hUt ⟨hgU, hgI y⟩), ?_⟩)
      rw [mem_preimage, ← hyq, φ.right_inv (hUt ⟨hgU, hgI y⟩)]
      exact hgU
    · rw [hfix y hy] at hyq
      exact hq ⟨y, edgewiseSubdivisionRealizationMap_injective (hf hyq)⟩
  refine ⟨G, hG, ?_, fun x hx => ?_, fun x hx => ?_, fun ρ hρ => ?_,
    fun T S hS hTS hfT x hx => ?_, fun T ℓ c hℓ hTℓ hfT x => ?_⟩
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
  · -- A set read in the chart as a convex set `S`: over `chartComplex`, the Euclidean perturbation
    -- keeps `S`, and off it `G` is `f ∘ π`.
    by_cases hxψ : x ∈ range ψ.realizationMap
    · obtain ⟨y, rfl⟩ := hxψ
      have hgS : g y ∈ S := hconv S hS
        (fun _ _ hzA hzS hzz' => extChartAt_mem_of_support_subset hTS hfT
          (hcl (subset_closure hzA)) hzS hzz') y (by rw [← hφψ]; exact (hTS _ (hfψ y)).mp hx)
      rw [hGψ']
      exact (hTS _ (φ.map_target (hgt y))).mpr (by rwa [φ.right_inv (hgt y)])
    · rw [hGout x hxψ]
      exact hx
  · -- A set read in the chart as the boundary hyperplane of a half-space containing the target:
    -- read in the chart, `f` meets it exactly on the faces of `chartComplex` with all vertices in
    -- it, so the Euclidean perturbation meets it exactly where `φ ∘ f ∘ π` does.
    have hF₀ (z : Realization (chartComplex I f x₀)) :
        ℓ (F₀ z) = c ↔ ∀ v ∈ z.val.support, ℓ (F₀ (vertex _ v)) = c := by
      have hz : f (j₀ z) ∈ φ.source := hsrc ⟨z, rfl⟩
      rw [show ℓ (F₀ z) = c ↔ f (j₀ z) ∈ T from (hTℓ _ hz).symm, hfT _ hz,
        support_realizationMap, Finset.forall_mem_image]
      refine forall₂_congr fun v _ => ?_
      rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex]
      exact hTℓ _ (hsrc ⟨_, rfl⟩)
    have hgT := hhyp ℓ c (fun z => hℓ _ (φ.map_source (hsrc ⟨z, rfl⟩))) hF₀
    by_cases hxψ : x ∈ range ψ.realizationMap
    · obtain ⟨y, rfl⟩ := hxψ
      rw [hGψ', hTℓ _ (φ.map_target (hgt y)), φ.right_inv (hgt y), hgT y, hTℓ _ (hfψ y), hφψ]
    · rw [hGout x hxψ, comp_apply]

end TauCeti
