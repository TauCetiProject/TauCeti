/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.PL.LinearChart
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.HalfSpace
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Subcomplex
import TauCeti.Analysis.Normed.Module.HalfSpace
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Boundary.Invariance.HalfSpace
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Complex
import TauCeti.Geometry.Manifold.SmoothTriangulation.Compact
import TauCeti.Geometry.Manifold.SmoothTriangulation.Differential
import TauCeti.Geometry.Manifold.SmoothTriangulation.Edgewise
import TauCeti.Geometry.Manifold.SmoothTriangulation.StarImmersion
import TauCeti.Geometry.Manifold.SmoothTriangulation.Immersion

/-!
# Compact smooth manifolds are PL manifolds

Every compact Hausdorff `C¹` manifold `M` whose model with corners `I : ModelWithCorners ℝ E H`
has range a closed half-space `{y | c ≤ ℓ y}`, as for Mathlib's `𝓡∂ d`, or the whole model space
(`ℓ = 0` and `c = 0`), has a smooth triangulation `f : |K| ≃ₜ M` meeting the boundary of `M` in a
full subcomplex, whose realization carries a PL atlas modelled on `H` (for `TauCeti.PLGroupoid I`),
in which the chart at a vertex `v` is the secant map of a chart of `M` read through `f`: on the
open star of `v`, read in `E` through `I`, it is the map linear in barycentric coordinates on
every simplex which agrees with `φ ∘ f` at the vertices, for an extended chart `φ` of `M` whose
source contains the image of the closed star of `v`
(`TauCeti.exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_of_range_eq`). This is the compact
case of the existence half of Whitehead's theorem that a smooth manifold has a PL structure
compatible with its smooth one (Whitehead, *On C¹-complexes*; Munkres, *Elementary Differential
Topology*, Theorem 10.6), for manifolds with or without boundary. The compatibility is recorded
only on `|K|`, through the smooth triangulation and the secant-map charts. Carried to `M` by the
triangulation, the atlas makes `M` itself a PL manifold
(`TauCeti.exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold_of_range_eq`); that statement
records only the PL atlas on `M`. The model space is not assumed finite-dimensional: for nonempty
`M` this follows from compactness (`FiniteDimensional.of_locallyCompact_manifold`).

The proof starts from a smooth triangulation in which every closed vertex star lies in the source
of a chart and which meets the boundary in a full subcomplex
(`TauCeti.exists_isSmoothTriangulation_forall_mapsTo_closedStar_of_range_eq` for the cover by
chart sources), obtained from the Cairns–Whitehead theorem for compact manifolds applied to a
cover by balls of half a Lebesgue number of the chart cover. Read in its extended chart, the
part of the triangulation over the chart (`TauCeti.chartComplex`) is an injective star immersion
into `E`, so its secant maps on fine edgewise subdivisions are closed embeddings
(`TauCeti.IsStarImmersion.eventually_isClosedEmbedding_secantMap_edgewiseSubdivision`). For a
subdivision fine for every vertex, the closed star of a vertex `u` of the subdivision lies over
the chart of an original vertex among the entries of `u`, so the secant map there is injective on
the closed star of `u`. Its values are convex combinations of points of the half-space `range I`,
and it reads a point on the boundary hyperplane exactly when every vertex of its carrier is read
there (`LinearMap.apply_linearExtension_eq_iff_of_le`), that is, exactly when the point is sent
to the boundary of `M`. So, read on the image of the open star in the chart of `M`, it is a
continuous injection of a relatively open subset of the half-space into the half-space which keeps
the boundary hyperplane and its complement, and it maps the open star onto a set open in the
half-space by invariance of domain in half-spaces
(`TauCeti.image_mem_nhdsWithin_setOfPred_le_of_continuousOn_of_injOn`). These linear vertex-star
charts, read in `H` through `I`, form a PL atlas
(`AbstractSimplicialComplex.exists_chartedSpace_hasGroupoid_PLGroupoid_of_injOn_linearExtension`).

No link condition is used, so this does not show that `K` is a combinatorial manifold.

## Main results

* `TauCeti.exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_of_range_eq`: a compact Hausdorff
  `Cⁿ` manifold, `1 ≤ n`, whose model has range a closed half-space, has a `C^(min n ∞)`
  triangulation by a finite complex, meeting the boundary in a full subcomplex, whose realization
  has a PL atlas of secant maps of charts of `M`; with the cases
  `TauCeti.exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_modelWithCornersEuclideanHalfSpace`
  of `𝓡∂ d` and `TauCeti.exists_isSmoothTriangulation_hasGroupoid_PLGroupoid` of a boundaryless
  model.
* `TauCeti.exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold_of_range_eq`: a compact
  Hausdorff `C¹` manifold whose model `I : ModelWithCorners ℝ E H` has range a closed half-space
  has an atlas modelled on `H` with coordinate changes in `TauCeti.PLGroupoid I`; with the cases
  `exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold_modelWithCornersEuclideanHalfSpace`
  of `𝓡∂ d` and `TauCeti.exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold` of a
  boundaryless model.

## References

* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Theorems 8.4 and 10.6.
-/

public section

open Set Function Filter Topology AbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold ContDiff

namespace TauCeti

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {ℓ : E →L[ℝ] ℝ} {c : ℝ}

section Subdivision

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {f : Realization K → M}
  {x₀ : M} {k : ℕ}

/-- **Closed stars over a chart.** If `f` maps the closed star of an entry of a vertex `u` of the
`k`-th edgewise subdivision into the source of the chart at `x₀`, then the closed star of `u`
lies over the edgewise subdivision of `chartComplex`. -/
private theorem mem_range_edgewiseChartMap_of_mem_closedStarRealization
    [DecidableEq (K.EdgewiseVertex k)] {u : K.EdgewiseVertex k} {l : Fin k}
    (hv : MapsTo f (K.closedStarRealization {u.val l}) (extChartAt I x₀).source)
    {y : Realization (K.edgewiseSubdivision k)}
    (hy : y ∈ (K.edgewiseSubdivision k).closedStarRealization {u}) :
    y ∈ range (edgewiseChartMap I f x₀ k).realizationMap := by
  classical
  rw [mem_range_realizationMap_edgewiseChartMap_iff,
    _root_.PreAbstractSimplicialComplex.mem_map_edgewiseSubdivision_iff]
  refine ⟨support_mem _ y, ?_⟩
  rw [mem_map_chartComplex_iff (OrderEmbedding.coe_subtype _)]
  have hyu := ((K.edgewiseSubdivision k).mem_closedStarRealization_iff).mp hy
  have hσ' := _root_.PreAbstractSimplicialComplex.biUnion_image_mem_of_mem_edgewiseSubdivision hyu
  have hsub : y.val.support.biUnion (fun w => Finset.univ.image w.val) ⊆
      (y.val.support ∪ {u}).biUnion (fun w => Finset.univ.image w.val) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
  have hu : u.val l ∈ (y.val.support ∪ {u}).biUnion (fun w => Finset.univ.image w.val) :=
    Finset.mem_biUnion.mpr ⟨u, by simp, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  obtain ⟨w, hw⟩ := support_nonempty _ y
  refine ⟨(K.isRelLowerSet_faces hσ').2 hsub ⟨w.val l, Finset.mem_biUnion.mpr
    ⟨w, hw, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩⟩, fun x hx => hv ?_⟩
  exact K.mem_closedStarRealization_of_support_subset hσ' (hx.trans hsub)
    (Finset.singleton_subset_iff.mpr hu)

/-- **The chart reading of the subdivision.** Read on the edgewise subdivision of `chartComplex`,
the linear extension of the values of `φ ∘ f ∘ π` at the vertices of the edgewise subdivision of
`K` is the secant map of `φ ∘ f`, read on `chartComplex`, on its edgewise subdivision. -/
private theorem linearExtension_edgewiseChartMap [DecidableEq (K.EdgewiseVertex k)]
    (z : Realization ((chartComplex I f x₀).edgewiseSubdivision k)) :
    (K.edgewiseSubdivision k).linearExtension
        (fun w => extChartAt I x₀ (f (edgewiseSubdivisionRealizationMap K k (vertex _ w))))
        ((edgewiseChartMap I f x₀ k).realizationMap z) =
      ((chartComplex I f x₀).edgewiseSubdivision k).secantMap
        ((extChartAt I x₀ ∘ f ∘ (chartMap I f x₀).realizationMap) ∘
          edgewiseSubdivisionRealizationMap (chartComplex I f x₀) k) z := by
  rw [linearExtension_realizationMap, linearExtension_apply, secantMap_apply,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun w _ => congrArg _ ?_
  simp only [Function.comp_apply]
  rw [← edgewiseSubdivisionRealizationMap_realizationMap_edgewiseChartMap,
    _root_.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex]

/-- **Closed stars in the chart source.** If `f` maps the closed star of an entry of a vertex `u`
of the `k`-th edgewise subdivision into the source of the chart at `x₀`, then `f`, read through
the edgewise realization map, maps the closed star of `u` there. -/
private theorem mapsTo_closedStarRealization_extChartAt_source
    [DecidableEq (K.EdgewiseVertex k)] {u : K.EdgewiseVertex k} {l : Fin k}
    (hv : MapsTo f (K.closedStarRealization {u.val l}) (extChartAt I x₀).source) :
    MapsTo (f ∘ edgewiseSubdivisionRealizationMap K k)
      ((K.edgewiseSubdivision k).closedStarRealization {u}) (extChartAt I x₀).source := by
  intro x hx
  obtain ⟨z, rfl⟩ := mem_range_edgewiseChartMap_of_mem_closedStarRealization hv hx
  rw [comp_apply, edgewiseSubdivisionRealizationMap_realizationMap_edgewiseChartMap]
  exact apply_realizationMap_chartMap_mem_extChartAt_source _

/-- **Injective secant maps on closed stars.** Under the hypothesis of
`mapsTo_closedStarRealization_extChartAt_source`, if the secant map of `φ ∘ f` on the `k`-th
edgewise subdivision of `chartComplex` is injective, then the linear extension of the values of
`φ ∘ f ∘ π` at the vertices of the edgewise subdivision of `K` is injective on the closed star of
`u`. -/
private theorem injOn_linearExtension_closedStarRealization
    [DecidableEq (K.EdgewiseVertex k)] {u : K.EdgewiseVertex k} {l : Fin k}
    (hv : MapsTo f (K.closedStarRealization {u.val l}) (extChartAt I x₀).source)
    (hinj : Injective (((chartComplex I f x₀).edgewiseSubdivision k).secantMap
        ((extChartAt I x₀ ∘ f ∘ (chartMap I f x₀).realizationMap) ∘
          edgewiseSubdivisionRealizationMap (chartComplex I f x₀) k))) :
    InjOn ((K.edgewiseSubdivision k).linearExtension
        (fun w => extChartAt I x₀ (f (edgewiseSubdivisionRealizationMap K k (vertex _ w)))))
      ((K.edgewiseSubdivision k).closedStarRealization {u}) := by
  intro y hy y' hy' hyy'
  obtain ⟨z, rfl⟩ := mem_range_edgewiseChartMap_of_mem_closedStarRealization hv hy
  obtain ⟨z', rfl⟩ := mem_range_edgewiseChartMap_of_mem_closedStarRealization hv hy'
  rw [linearExtension_edgewiseChartMap, linearExtension_edgewiseChartMap] at hyy'
  rw [hinj hyy']

/-- **Secant maps of the part over a chart.** For an injective `Cⁿ` star immersion `f`, `1 ≤ n`,
of a complex on a finite vertex type, the secant map of `f`, read in the chart at `x₀` on the part
`chartComplex` of the complex over the chart, is a closed embedding on all sufficiently fine
edgewise subdivisions. -/
private theorem eventually_isClosedEmbedding_secantMap_chartComplex [Finite ι]
    [IsManifold I n M] (hn : 1 ≤ n)
    (hf : IsStarMImmersion I n f) (hfi : Injective f) (x₀ : M) :
    ∀ᶠ k in atTop, IsClosedEmbedding
      (((chartComplex I f x₀).edgewiseSubdivision k).secantMap
        ((extChartAt I x₀ ∘ f ∘ (chartMap I f x₀).realizationMap) ∘
          edgewiseSubdivisionRealizationMap (chartComplex I f x₀) k)) := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le hn
  have hsrc (y : Realization (chartComplex I f x₀)) :
      f ((chartMap I f x₀).realizationMap y) ∈ (extChartAt I x₀).source :=
    apply_realizationMap_chartMap_mem_extChartAt_source y
  have hstar := (hf.comp_realizationMap_of_injective (chartMap I f x₀)
    chartMap_injective).isStarImmersion_extChartAt_comp (x₀ := x₀)
      (by rintro _ ⟨y, rfl⟩; exact hsrc y)
  refine hstar.eventually_isClosedEmbedding_secantMap_edgewiseSubdivision hn fun a b hab => ?_
  refine realizationMap_chartMap_injective (hfi ?_)
  exact (extChartAt I x₀).injOn (hsrc a) (hsrc b) hab

end Subdivision

section HalfSpace

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι} {x₀ : M} {u : ι}

omit [DecidableEq ι] in
/-- If `f` maps the vertices of the carrier of `x` into the source of the extended chart `φ` at
`x₀`, the secant map of `φ ∘ f`, the linear extension of the values of `φ ∘ f` at the vertices,
takes `x` into the range of the model. -/
private theorem linearExtension_extChartAt_mem_range {f : Realization K → M} {x : Realization K}
    (hx : ∀ w ∈ x.val.support, f (vertex K w) ∈ (extChartAt I x₀).source) :
    K.linearExtension (fun w => extChartAt I x₀ (f (vertex K w))) x ∈ range I :=
  I.convex_range.linearExtension_mem fun w hw =>
    extChartAt_target_subset_range _ ((extChartAt I x₀).map_source (hx w hw))

/-- If `f` maps the closed star of `u` into the source of the extended chart `φ` at `x₀`, the
secant map of `φ ∘ f` maps the open star of `u` into the range of the model. -/
private theorem image_linearExtension_extChartAt_subset_range {f : Realization K → M}
    (hsrc : MapsTo f (K.closedStarRealization {u}) (extChartAt I x₀).source) :
    K.linearExtension (fun w => extChartAt I x₀ (f (vertex K w))) '' K.openStarRealization u ⊆
      range I := by
  rintro _ ⟨x, hx, rfl⟩
  exact linearExtension_extChartAt_mem_range fun w hw =>
    hsrc (K.vertex_mem_closedStarRealization_of_mem_support
      (K.openStarRealization_subset_closedStarRealization u hx) hw)

omit [DecidableEq ι] in
/-- **Secant maps read the boundary like the chart.** For a model with range a closed half-space,
let `f` send `x` and the vertices of its carrier into the source of the extended chart `φ` at
`x₀`, and send `x` to the boundary of `M` exactly when it sends every vertex of its carrier there.
Then the secant map of `φ ∘ f` reads `x` in the interior of the half-space exactly when `φ`
reads `f x` there. -/
private theorem linearExtension_extChartAt_mem_interior_range_iff [FiniteDimensional ℝ E]
    (hI : range I = {y | c ≤ ℓ y}) {f : Realization K → M} {x : Realization K}
    (hfx : f x ∈ (extChartAt I x₀).source)
    (hx : ∀ w ∈ x.val.support, f (vertex K w) ∈ (extChartAt I x₀).source)
    (hbd : f x ∈ I.boundary M ↔ ∀ w ∈ x.val.support, f (vertex K w) ∈ I.boundary M) :
    K.linearExtension (fun w => extChartAt I x₀ (f (vertex K w))) x ∈ interior (range I) ↔
      extChartAt I x₀ (f x) ∈ interior (range I) := by
  have hmem (y : E) (hy : y ∈ range I) : c ≤ ℓ y := by rw [hI] at hy; exact hy
  rw [hI, ← not_iff_not,
    ℓ.notMem_interior_setOfPred_le_iff (hmem _ (linearExtension_extChartAt_mem_range hx)),
    ℓ.notMem_interior_setOfPred_le_iff (hmem _ (extChartAt_target_subset_range _
      ((extChartAt I x₀).map_source hfx)))]
  refine and_congr_right fun hℓ => ?_
  -- The secant map is on the hyperplane exactly when every vertex of the carrier is.
  have := LinearMap.apply_linearExtension_eq_iff_of_le (ℓ : E →ₗ[ℝ] ℝ)
    (fun w => extChartAt I x₀ (f (vertex K w))) x fun w hw =>
      hmem _ (extChartAt_target_subset_range _ ((extChartAt I x₀).map_source (hx w hw)))
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this, ← ModelWithCorners.mem_boundary_iff_extChartAt_eq_of_range_eq hℓ hI hfx,
    hbd]
  exact forall₂_congr fun w hw =>
    (ModelWithCorners.mem_boundary_iff_extChartAt_eq_of_range_eq hℓ hI (hx w hw)).symm

/-- **Secant charts are open in a half-space.** For a model with range a closed half-space, let
`f : |K| ≃ₜ M` send a point to the boundary of `M` exactly when it sends every vertex of its
carrier there. If `f` maps the closed star of `u` into the source of the extended chart `φ` at
`x₀` and the secant map of `φ ∘ f` is injective there, then it maps the open star of `u` onto a
set open in the range of the model: by invariance of domain in the half-space, since it keeps the
boundary hyperplane and its complement. -/
private theorem isOpen_preimage_image_linearExtension_extChartAt [FiniteDimensional ℝ E]
    (hI : range I = {y | c ≤ ℓ y}) (f : Realization K ≃ₜ M)
    (hbd : ∀ x, f x ∈ I.boundary M ↔ ∀ w ∈ x.val.support, f (vertex K w) ∈ I.boundary M)
    (hsrc : MapsTo f (K.closedStarRealization {u}) (extChartAt I x₀).source)
    (hinj : InjOn (K.linearExtension (fun w => extChartAt I x₀ (f (vertex K w))))
      (K.closedStarRealization {u})) :
    IsOpen (I ⁻¹' (K.linearExtension (fun w => extChartAt I x₀ (f (vertex K w))) ''
      K.openStarRealization u)) := by
  set φ := extChartAt I x₀
  set O := K.openStarRealization u
  have hOS : O ⊆ K.closedStarRealization {u} := K.openStarRealization_subset_closedStarRealization u
  have hfO : IsOpen (f '' O) := f.isOpenMap _ (K.isOpen_openStarRealization u)
  -- Read the secant map on the image of the open star in the chart.
  let h : E → E := K.linearExtension (fun w => φ (f (vertex K w))) ∘ f.symm ∘ φ.symm
  have hh {x : Realization K} (hx : x ∈ O) :
      h (φ (f x)) = K.linearExtension (fun w => φ (f (vertex K w))) x := by
    simp only [h, Function.comp_apply, φ.left_inv (hsrc (hOS hx)), f.symm_apply_apply]
  have hhW : h '' (φ '' (f '' O)) = K.linearExtension (fun w => φ (f (vertex K w))) '' O := by
    rw [image_image, image_image]
    exact image_congr fun x hx => hh hx
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨x, hx, hxa⟩
  have key : h '' (φ '' (f '' O)) ∈ 𝓝[range I] (h (φ (f x))) := by
    rw [hI]
    refine image_mem_nhdsWithin_setOfPred_le_of_continuousOn_of_injOn (ℓ := ℓ) (c := c) ?_ ?_ ?_ ?_
      ?_ rfl ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      rw [← hI, ← map_extChartAt_nhds' (hsrc (hOS hx'))]
      exact image_mem_map (hfO.mem_nhds ⟨x', hx', rfl⟩)
    · rintro _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      rw [← hI]
      exact extChartAt_target_subset_range _ (φ.map_source (hsrc (hOS hx')))
    · refine ((continuous_linearExtension _).comp f.symm.continuous).comp_continuousOn
        ((continuousOn_extChartAt_symm _).mono ?_)
      rintro _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      exact φ.map_source (hsrc (hOS hx'))
    · rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩ _ ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩ h₁₂
      rw [hh hx₁, hh hx₂] at h₁₂
      rw [hinj (hOS hx₁) (hOS hx₂) h₁₂]
    · rintro _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      rw [← hI, hh hx']
      exact linearExtension_extChartAt_mem_interior_range_iff hI (hsrc (hOS hx'))
        (fun w hw => hsrc (K.vertex_mem_closedStarRealization_of_mem_support (hOS hx') hw))
        (hbd x')
  rw [hh hx, hhW, hxa] at key
  rw [← I.symm_map_nhdsWithin_range a, Filter.mem_map]
  filter_upwards [inter_mem key self_mem_nhdsWithin] with y hy
  rw [mem_preimage, mem_preimage, I.right_inv hy.2]
  exact hy.1

end HalfSpace

-- The vertex type is existential, so its closed stars use classical decidable equality.
open Classical in
/-- The case of `TauCeti.exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_of_range_eq` with a
finite-dimensional model space. -/
private theorem exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_of_range_eq_aux
    [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [IsManifold I n M] (hn : 1 ≤ n)
    (hI : range I = {y | c ≤ ℓ y}) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation I (min n ∞) f ∧
      (∀ x, f x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ I.boundary M) ∧
      ∃ C : ChartedSpace H (Realization K),
        let := C
        HasGroupoid (Realization K) (PLGroupoid I) ∧
        ∀ v, (chartAt H (vertex K v)).source = K.openStarRealization v ∧
          ∃ x₀ : M, MapsTo f (K.closedStarRealization {v}) (extChartAt I x₀).source ∧
            EqOn (extChartAt I (vertex K v)) (K.secantMap (extChartAt I x₀ ∘ f))
              (K.openStarRealization v) := by
  classical
  obtain ⟨ι₀, K₀, f₀, hι₀, hf₀, hst, hbd₀⟩ :=
    exists_isSmoothTriangulation_forall_mapsTo_closedStar_of_range_eq (I := I) (M := M) hn hI
      (U := fun x : M => (extChartAt I x).source) (isOpen_extChartAt_source (I := I))
      (eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y, mem_extChartAt_source (I := I) y⟩)
  choose x₀ hx₀ using hst
  let := LinearOrder.lift' _ (Finite.equivFin ι₀).injective
  have : IsManifold I (min n ∞) M := IsManifold.of_le (min_le_left _ _)
  have : IsManifold I 1 M := IsManifold.of_le hn
  have hn' : 1 ≤ min n ∞ := le_min hn (by exact_mod_cast le_top)
  -- A subdivision fine enough for the chart of every vertex.
  obtain ⟨k, hk, hemb⟩ := ((eventually_ne_atTop 0).and (eventually_all.mpr fun v =>
    eventually_isClosedEmbedding_secantMap_chartComplex hn'
      hf₀.isStarMImmersion f₀.injective (x₀ v))).exists
  let K := K₀.edgewiseSubdivision k
  let f := (edgewiseSubdivisionRealizationHomeomorph K₀ hk).trans f₀
  have hf (x : Realization K) : f x = f₀ (edgewiseSubdivisionRealizationMap K₀ k x) := by
    rw [Homeomorph.trans_apply, edgewiseSubdivisionRealizationHomeomorph_apply]
  -- The edgewise realization map is linear on simplices, so it keeps the boundary invariant.
  have hbd (x : Realization K) :
      f x ∈ I.boundary M ↔ ∀ w ∈ x.val.support, f (vertex K w) ∈ I.boundary M := by
    simp only [hf]
    exact iff_forall_mem_support_of_val_eq_linearExtension (P := (f₀ · ∈ I.boundary M)) hbd₀
      val_edgewiseSubdivisionRealizationMap_eq_linearExtension x
  let v (u : K₀.EdgewiseVertex k) : ι₀ := u.val ⟨0, Nat.pos_of_ne_zero hk⟩
  let p (u w : K₀.EdgewiseVertex k) : E := extChartAt I (x₀ (v u)) (f (vertex K w))
  -- `hx₀` uses classical decidable equality on `ι₀`, the closed star here that of the new order.
  have hv (u : K₀.EdgewiseVertex k) : MapsTo f₀
      (K₀.closedStarRealization {u.val ⟨0, Nat.pos_of_ne_zero hk⟩})
      (extChartAt I (x₀ (v u))).source := by
    convert hx₀ (v u)
  -- The closed star of `u` lies over the chart of `v u`.
  have hsrc (u : K₀.EdgewiseVertex k) :
      MapsTo f (K.closedStarRealization {u}) (extChartAt I (x₀ (v u))).source := fun x hx => by
    rw [hf]
    exact mapsTo_closedStarRealization_extChartAt_source (hv u) hx
  have hinj (u : K₀.EdgewiseVertex k) :
      InjOn (K.linearExtension (p u)) (K.closedStarRealization {u}) := by
    simpa only [p, hf] using
      injOn_linearExtension_closedStarRealization (hv u) (hemb (v u)).injective
  obtain ⟨C, hC, hchart⟩ := exists_chartedSpace_hasGroupoid_PLGroupoid_of_injOn_linearExtension I p
    hinj (fun u => image_linearExtension_extChartAt_subset_range (hsrc u))
    fun u => isOpen_preimage_image_linearExtension_extChartAt hI f hbd (hsrc u) (hinj u)
  refine ⟨_, K, f, inferInstance, hf₀.edgewiseSubdivisionRealizationHomeomorph_trans hk, hbd, C, hC,
    fun u => ⟨(hchart u).1, x₀ (v u), fun x hx => hsrc u (by convert hx), fun x hx => ?_⟩⟩
  -- `p u` is the family of values of `φ ∘ f` at the vertices.
  rw [(hchart u).2 hx, linearExtension_apply, secantMap_apply, Finsupp.linearCombination_apply]
  rfl

-- The vertex type is existential, so its closed stars use classical decidable equality.
open Classical in
/-- **Compact smooth manifolds modelled on a half-space are PL manifolds (Whitehead).** Let `M` be
a compact Hausdorff `Cⁿ` manifold, `1 ≤ n`, whose model with corners `I : ModelWithCorners ℝ E H`
has range the closed half-space `{y | c ≤ ℓ y}`, as for Mathlib's `𝓡∂ d`; for `ℓ = 0` and `c = 0`
it is a manifold without boundary. Then `M` has a `C^(min n ∞)` triangulation `f : |K| ≃ₜ M` by a
complex on a finite vertex type, meeting the boundary of `M` in a full subcomplex, whose
realization has an atlas modelled on `H` with coordinate changes in `TauCeti.PLGroupoid I`. The
chart at a vertex `v` is a secant map of a chart of `M`: its source is the open star of `v`, and
there, read in `E` through `I`, it agrees with the secant map of `φ ∘ f`, for the extended chart
`φ` at a point `x₀` whose source contains the image of the closed star of `v`. -/
theorem exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_of_range_eq [CompactSpace M]
    [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) (hI : range I = {y | c ≤ ℓ y}) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation I (min n ∞) f ∧
      (∀ x, f x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ I.boundary M) ∧
      ∃ C : ChartedSpace H (Realization K),
        let := C
        HasGroupoid (Realization K) (PLGroupoid I) ∧
        ∀ v, (chartAt H (vertex K v)).source = K.openStarRealization v ∧
          ∃ x₀ : M, MapsTo f (K.closedStarRealization {v}) (extChartAt I x₀).source ∧
            EqOn (extChartAt I (vertex K v)) (K.secantMap (extChartAt I x₀ ∘ f))
              (K.openStarRealization v) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · -- The empty manifold is triangulated by the empty complex, with the empty atlas.
    obtain ⟨V, K, f, hV, hf, hfbd⟩ := exists_isSmoothTriangulation_of_range_eq (I := I) (M := M)
      hn hI
    have : IsEmpty (Realization K) := Function.isEmpty f
    have : IsEmpty V := Function.isEmpty (vertex K)
    let C := ChartedSpace.empty H (Realization K)
    exact ⟨V, K, f, hV, hf, hfbd, C, @HasGroupoid.mk _ _ _ _ C _ fun he => he.elim, isEmptyElim⟩
  · -- A nonempty compact manifold is modelled on a finite-dimensional space, by Riesz.
    have := FiniteDimensional.of_locallyCompact_manifold M I
    exact exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_of_range_eq_aux hn hI

-- The vertex type is existential, so its closed stars use classical decidable equality.
open Classical in
/-- **Compact smooth manifolds with boundary are PL manifolds (Whitehead).** A compact Hausdorff
`Cⁿ` manifold `M`, `1 ≤ n`, modelled on Mathlib's half-space `𝓡∂ d`, has a `C^(min n ∞)`
triangulation `f : |K| ≃ₜ M` by a complex on a finite vertex type, meeting the boundary of `M` in
a full subcomplex, whose realization has an atlas modelled on `EuclideanHalfSpace d` with
coordinate changes in `TauCeti.PLGroupoid (𝓡∂ d)`, in which the chart at a vertex `v` is a secant
map of a chart of `M` on the open star of `v`. -/
theorem exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_modelWithCornersEuclideanHalfSpace
    {d : ℕ} [NeZero d] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) n M] (hn : 1 ≤ n) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation (𝓡∂ d) (min n ∞) f ∧
      (∀ x, f x ∈ (𝓡∂ d).boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ (𝓡∂ d).boundary M) ∧
      ∃ C : ChartedSpace (EuclideanHalfSpace d) (Realization K),
        let := C
        HasGroupoid (Realization K) (PLGroupoid (𝓡∂ d)) ∧
        ∀ v, (chartAt (EuclideanHalfSpace d) (vertex K v)).source = K.openStarRealization v ∧
          ∃ x₀ : M, MapsTo f (K.closedStarRealization {v}) (extChartAt (𝓡∂ d) x₀).source ∧
            EqOn (extChartAt (𝓡∂ d) (vertex K v)) (K.secantMap (extChartAt (𝓡∂ d) x₀ ∘ f))
              (K.openStarRealization v) :=
  exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_of_range_eq hn (ℓ := EuclideanSpace.proj 0)
    (c := 0) (range_modelWithCornersEuclideanHalfSpace d)

-- The vertex type is existential, so its closed stars use classical decidable equality.
open Classical in
/-- **Compact smooth manifolds are PL manifolds (Whitehead).** A compact Hausdorff `Cⁿ` manifold
`M`, `1 ≤ n`, modelled on a boundaryless model with corners `I : ModelWithCorners ℝ E H`, has a
`C^(min n ∞)` triangulation `f : |K| ≃ₜ M` by a complex on a finite vertex type whose realization
has an atlas modelled on `H` with coordinate changes in `TauCeti.PLGroupoid I`, in which the chart
at a vertex `v` is a secant map of a chart of `M`: its source is the open star of `v`, and there,
read in `E` through `I`, it agrees with the secant map of `φ ∘ f`, for the extended chart `φ` at a
point `x₀` whose source contains the image of the closed star of `v`. -/
theorem exists_isSmoothTriangulation_hasGroupoid_PLGroupoid [I.Boundaryless] [CompactSpace M]
    [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation I (min n ∞) f ∧
      ∃ C : ChartedSpace H (Realization K),
        let := C
        HasGroupoid (Realization K) (PLGroupoid I) ∧
        ∀ v, (chartAt H (vertex K v)).source = K.openStarRealization v ∧
          ∃ x₀ : M, MapsTo f (K.closedStarRealization {v}) (extChartAt I x₀).source ∧
            EqOn (extChartAt I (vertex K v)) (K.secantMap (extChartAt I x₀ ∘ f))
              (K.openStarRealization v) := by
  obtain ⟨ι, K, f, hι, hf, -, hC⟩ :=
    exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_of_range_eq (I := I) (M := M) hn
      (ℓ := 0) (c := 0) (by simp [I.range_eq_univ])
  exact ⟨ι, K, f, hι, hf, hC⟩

variable (I) in
/-- **Compact smooth manifolds modelled on a half-space are PL manifolds.** A compact Hausdorff
`C¹` manifold whose model with corners `I : ModelWithCorners ℝ E H` has range the closed
half-space `{y | c ≤ ℓ y}` (the whole model space for `ℓ = 0` and `c = 0`) has an atlas modelled
on `H` whose coordinate changes are PL, that is, lie in `TauCeti.PLGroupoid I`. -/
theorem exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold_of_range_eq [CompactSpace M]
    [T2Space M] [IsManifold I 1 M] (hI : range I = {y | c ≤ ℓ y}) :
    ∃ C : ChartedSpace H M, @HasGroupoid H _ M _ C (PLGroupoid I) := by
  obtain ⟨ι, K, f, -, -, -, C, hC, -⟩ :=
    exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_of_range_eq (I := I) (M := M) (n := 1)
      le_rfl hI
  let := C
  exact ⟨_, f.symm.pullback_hasGroupoid _⟩

/-- **Compact smooth manifolds with boundary are PL manifolds.** A compact Hausdorff `C¹` manifold
modelled on Mathlib's half-space `𝓡∂ d` has an atlas modelled on `EuclideanHalfSpace d` whose
coordinate changes lie in `TauCeti.PLGroupoid (𝓡∂ d)`. -/
theorem exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold_modelWithCornersEuclideanHalfSpace
    {d : ℕ} [NeZero d] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) 1 M] :
    ∃ C : ChartedSpace (EuclideanHalfSpace d) M,
      @HasGroupoid (EuclideanHalfSpace d) _ M _ C (PLGroupoid (𝓡∂ d)) :=
  exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold_of_range_eq (𝓡∂ d)
    (ℓ := EuclideanSpace.proj 0) (c := 0) (range_modelWithCornersEuclideanHalfSpace d)

variable (I) in
/-- **Compact smooth manifolds are PL manifolds.** A compact Hausdorff `C¹` manifold modelled on
a boundaryless model with corners `I : ModelWithCorners ℝ E H` has an atlas modelled on `H` whose
coordinate changes are PL, that is, lie in `TauCeti.PLGroupoid I`. -/
theorem exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold [I.Boundaryless] [CompactSpace M]
    [T2Space M] [IsManifold I 1 M] :
    ∃ C : ChartedSpace H M, @HasGroupoid H _ M _ C (PLGroupoid I) :=
  exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold_of_range_eq I (ℓ := 0) (c := 0)
    (by simp [I.range_eq_univ])

end TauCeti
