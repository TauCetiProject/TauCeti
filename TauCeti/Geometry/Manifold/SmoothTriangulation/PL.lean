/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.PL.LinearChart
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Subcomplex
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Complex
import TauCeti.Geometry.Manifold.SmoothTriangulation.Compact
import TauCeti.Geometry.Manifold.SmoothTriangulation.Differential
import TauCeti.Geometry.Manifold.SmoothTriangulation.Edgewise
import TauCeti.Geometry.Manifold.SmoothTriangulation.StarImmersion
import TauCeti.Geometry.Manifold.SmoothTriangulation.Immersion

/-!
# Compact smooth manifolds are PL manifolds

Every compact Hausdorff `C¹` manifold `M` without boundary, modelled on a boundaryless model with
corners `I : ModelWithCorners ℝ E H`, has a smooth triangulation `f : |K| ≃ₜ M` whose realization
carries a PL atlas modelled on `H` (for `TauCeti.PLGroupoid I`), in which the chart at a vertex `v`
is the secant map of a chart of `M` read through `f`: on the open star of `v`, read in `E` through
`I`, it is the map linear in barycentric coordinates on every simplex which agrees with `φ ∘ f` at
the vertices, for an extended chart `φ` of `M` whose source contains the image of the closed star
of `v`
(`TauCeti.exists_isSmoothTriangulation_hasGroupoid_PLGroupoid`). This is the compact, boundaryless
case of the existence half of Whitehead's theorem that a smooth manifold has a PL structure
compatible with its smooth one (Whitehead, *On C¹-complexes*; Munkres, *Elementary Differential
Topology*, Theorem 10.6). The compatibility is recorded only on `|K|`, through the smooth
triangulation and the secant-map charts. Carried to `M` by the triangulation, the atlas makes `M`
itself a PL manifold (`TauCeti.exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold`); that
statement records only the PL atlas on `M`. The model space is not
assumed finite-dimensional: for nonempty `M` this follows from compactness
(`FiniteDimensional.of_locallyCompact_manifold`).

The proof starts from a smooth triangulation in which every closed vertex star lies in the source
of a chart (`TauCeti.exists_isSmoothTriangulation_image_closedStar_subset` for the cover by
chart sources), obtained from the Cairns–Whitehead theorem for compact manifolds applied to a
cover by balls of half a Lebesgue number of the chart cover. Read in its extended chart, the
part of the
triangulation over the chart (`TauCeti.chartComplex`) is an injective star immersion into `E`,
so its secant maps on fine edgewise subdivisions are closed embeddings
(`TauCeti.IsStarImmersion.eventually_isClosedEmbedding_secantMap_edgewiseSubdivision`). For a
subdivision fine for every vertex, the closed star of a vertex `u` of the subdivision lies over
the chart of an original vertex among the entries of `u`, so the secant map there is injective on
the closed star of `u`. It maps the open star onto an open set by invariance of domain
(`IsOpen.image_of_continuousOn_of_injOn`, for `|K|` charted on `E` through `f` and the
homeomorphism `I : H ≃ₜ E` of the boundaryless model). These linear vertex-star charts, read in
`H` through `I`, form a PL atlas
(`AbstractSimplicialComplex.exists_chartedSpace_hasGroupoid_PLGroupoid_of_injOn_linearExtension`).

No link condition is used, so this does not show that `K` is a combinatorial manifold.

## Main results

* `TauCeti.exists_isSmoothTriangulation_hasGroupoid_PLGroupoid`: a compact Hausdorff `Cⁿ`
  manifold, `1 ≤ n`, modelled on a boundaryless `I`, has a `C^(min n ∞)` triangulation by a
  finite complex whose realization has a PL atlas of secant maps of charts of `M`.
* `TauCeti.exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold`: a compact Hausdorff `C¹`
  manifold modelled on a boundaryless `I : ModelWithCorners ℝ E H` has an atlas modelled on `H`
  with coordinate changes in `TauCeti.PLGroupoid I`.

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
    injective_chartMap).isStarImmersion_extChartAt_comp (x₀ := x₀)
      (by rintro _ ⟨y, rfl⟩; exact hsrc y)
  refine hstar.eventually_isClosedEmbedding_secantMap_edgewiseSubdivision hn fun a b hab => ?_
  refine ((_root_.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_injective_iff _).mpr
    injective_chartMap) (hfi ?_)
  exact (extChartAt I x₀).injOn (hsrc a) (hsrc b) hab

end Subdivision

-- The vertex type is existential, so its closed stars use classical decidable equality.
open Classical in
/-- The case of `TauCeti.exists_isSmoothTriangulation_hasGroupoid_PLGroupoid` with a
finite-dimensional model space. -/
private theorem exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_aux [FiniteDimensional ℝ E]
    [I.Boundaryless] [CompactSpace M] [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation I (min n ∞) f ∧
      ∃ C : ChartedSpace H (Realization K),
        let := C
        HasGroupoid (Realization K) (PLGroupoid I) ∧
        ∀ v, (chartAt H (vertex K v)).source = K.openStarRealization v ∧
          ∃ x₀ : M, MapsTo f (K.closedStarRealization {v}) (extChartAt I x₀).source ∧
            EqOn (extChartAt I (vertex K v)) (K.secantMap (extChartAt I x₀ ∘ f))
              (K.openStarRealization v) := by
  classical
  obtain ⟨ι₀, K₀, f₀, hι₀, hf₀, hst⟩ :=
    exists_isSmoothTriangulation_image_closedStar_subset (I := I) (M := M) hn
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
  let v (u : K₀.EdgewiseVertex k) : ι₀ := u.val ⟨0, Nat.pos_of_ne_zero hk⟩
  let p (u w : K₀.EdgewiseVertex k) : E :=
    extChartAt I (x₀ (v u)) (f₀ (edgewiseSubdivisionRealizationMap K₀ k (vertex _ w)))
  have hmem (u : K₀.EdgewiseVertex k) {y : Realization K}
      (hy : y ∈ K.closedStarRealization {u}) :=
    -- `hx₀` uses classical decidable equality on `ι₀`, the lemma that of the new order.
    mem_range_edgewiseChartMap_of_mem_closedStarRealization (l := ⟨0, Nat.pos_of_ne_zero hk⟩)
      (f := f₀) (x₀ := x₀ (v u)) (by convert hx₀ (v u)) hy
  have hinj (u : K₀.EdgewiseVertex k) :
      InjOn (K.linearExtension (p u)) (K.closedStarRealization {u}) := by
    intro y hy y' hy' hyy'
    obtain ⟨z, rfl⟩ := hmem u hy
    obtain ⟨z', rfl⟩ := hmem u hy'
    rw [linearExtension_edgewiseChartMap, linearExtension_edgewiseChartMap] at hyy'
    rw [(hemb (v u)).injective hyy']
  have hopen (u : K₀.EdgewiseVertex k) :
      IsOpen (K.linearExtension (p u) '' K.openStarRealization u) := by
    -- Invariance of domain, for `|K|` with the atlas carried from `M` along `f`, read in `E`
    -- through the homeomorphism `I : H → E`.
    let : ChartedSpace E H := I.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    let : ChartedSpace E M := ChartedSpace.comp E H M
    let := f.pullbackChartedSpace (H := E)
    exact IsOpen.image_of_continuousOn_of_injOn (F := E) (N := E)
      (K.isOpen_openStarRealization u) (continuous_linearExtension (p u)).continuousOn
      ((hinj u).mono (K.openStarRealization_subset_closedStarRealization u)) rfl
  obtain ⟨C, hC, hchart⟩ :=
    exists_chartedSpace_hasGroupoid_PLGroupoid_of_injOn_linearExtension I p hinj hopen
  refine ⟨_, K, f, inferInstance, hf₀.edgewiseSubdivisionRealizationHomeomorph_trans hk, C, hC,
    fun u => ⟨(hchart u).1, x₀ (v u), fun x hx => ?_, fun x hx => ?_⟩⟩
  · -- The closed star of `u` lies over the chart of `v u` (the statement's is classical).
    obtain ⟨z, rfl⟩ := hmem u (by convert hx)
    rw [hf, edgewiseSubdivisionRealizationMap_realizationMap_edgewiseChartMap]
    exact apply_realizationMap_chartMap_mem_extChartAt_source _
  · rw [(hchart u).2 hx, linearExtension_apply, secantMap_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun w _ => ?_
    rw [Function.comp_apply, hf]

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
  rcases isEmpty_or_nonempty M with hM | hM
  · -- The empty manifold is triangulated by the empty complex, with the empty atlas.
    obtain ⟨V, K, f, hV, hf⟩ := exists_isSmoothTriangulation (I := I) (M := M) hn
    have : IsEmpty (Realization K) := Function.isEmpty f
    have : IsEmpty V := Function.isEmpty (vertex K)
    let C : ChartedSpace H (Realization K) :=
      { atlas := ∅, chartAt := isEmptyElim, mem_chart_source := isEmptyElim,
        chart_mem_atlas := isEmptyElim }
    exact ⟨V, K, f, hV, hf, C, @HasGroupoid.mk _ _ _ _ C _ fun he => he.elim, isEmptyElim⟩
  · -- A nonempty compact manifold is modelled on a finite-dimensional space, by Riesz.
    have := FiniteDimensional.of_locallyCompact_manifold M I
    exact exists_isSmoothTriangulation_hasGroupoid_PLGroupoid_aux hn

/-- **Compact smooth manifolds are PL manifolds.** A compact Hausdorff `C¹` manifold modelled on
a boundaryless model with corners `I : ModelWithCorners ℝ E H` has an atlas modelled on `H` whose
coordinate changes are PL, that is, lie in `TauCeti.PLGroupoid I`. -/
theorem exists_chartedSpace_hasGroupoid_PLGroupoid_of_isManifold [I.Boundaryless] [CompactSpace M]
    [T2Space M] [IsManifold I 1 M] :
    ∃ C : ChartedSpace H M, @HasGroupoid H _ M _ C (PLGroupoid I) := by
  obtain ⟨ι, K, f, -, -, C, hC, -⟩ :=
    exists_isSmoothTriangulation_hasGroupoid_PLGroupoid (I := I) (M := M) (n := 1) le_rfl
  let := C
  exact ⟨_, f.symm.pullback_hasGroupoid _⟩

end TauCeti
