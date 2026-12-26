/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.ManifoldExtension
public import TauCeti.Geometry.Manifold.SmoothTriangulation.ManifoldRectification
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Approximation
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.ExtChartAt.Perturbation

/-!
# One chart step of the construction of a smooth triangulation

Let `f : |K| → M` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex on a finite vertex
type into a manifold modelled on a finite-dimensional real normed space, let `φ` be the extended
chart at a point `x₀`, and let `P` be a finite geometric complex in the chart target, for instance
a simplex of the chart still to be triangulated. This file enlarges the embedded complex by
`φ⁻¹(|P|)`, which is one step of Whitehead's and Munkres' construction of a smooth triangulation of
a manifold, with one step for each chart of a finite cover.

The step composes two theorems. The rectification
`TauCeti.IsStarMImmersion.eventually_exists_isStarMImmersion_and_injective_and_eq_sum` replaces
`f`, on a fine edgewise subdivision, by an injective star immersion `G` which is close to `f` in
the chart, agrees with `f` away from a neighbourhood `U` of `|P|`, and is linear in the chart on
every closed simplex meeting `φ⁻¹(|P|)`. The extension
`TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_eq_and_range_eq_union` then glues `G`, read
on a subdivision, with `φ⁻¹` on a triangulation of `|P|`, along the part of the complex over the
chart (`TauCeti.chartComplex`). The result is an injective star immersion `H` of a complex on
finitely many points of `M` with image `G(|K'|) ∪ φ⁻¹(|P|)`
(`TauCeti.IsStarMImmersion.eventually_exists_isStarMImmersion_range_eq_union`).

The perturbation may uncover part of the image of `f` near `φ⁻¹(|P|)`. For a model with range
`{y | c ≤ ℓ y}`, if `f` meets the boundary in whole closed carrier simplices near the
perturbation region, a sufficiently small perturbation keeps any compact set `C` in the interior
of the image of `f` covered (`TauCeti.exists_pos_forall_subset_interior_range_of_range_eq`, by
Brouwer's fixed-point theorem). For nonzero `ℓ`, the chart reads the boundary as a hyperplane
(`ModelWithCorners.mem_boundary_iff_extChartAt_eq_of_range_eq`), so the rectification preserves
it and the half-space covering theorem applies. The gained region is the interior in `M` of
`φ⁻¹(|P|)`, which can contain boundary points. This step assumes fineness over the chart and
boundary compatibility; it does not assert boundary compatibility of the enlarged complex, as
would be needed to iterate it.

When `M` has no boundary, the fine chart step is the zero-functional case `ℓ = 0`, `c = 0` of
this theorem. The boundaryless result
`TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range` first chooses a bounded
open neighbourhood `U` of `|P|` whose closure lies in the chart target, and then passes to a fine
edgewise subdivision of `K`, on which every closed simplex whose image meets `φ⁻¹(U)` is mapped
into the chart source. Thus `C` and `φ⁻¹` of the interior of `|P|` lie in the interior of the
image of `H`. This is the invariant that the induction over a finite cover of a compact manifold
by chart simplices preserves.

## Main results

* `TauCeti.IsStarMImmersion.eventually_exists_isStarMImmersion_range_eq_union`: on every fine
  edgewise subdivision, a perturbation `G` of `f` supported near `φ⁻¹(|P|)` and an injective star
  immersion of a complex on finitely many points of `M` with image `G(|K'|) ∪ φ⁻¹(|P|)`.
* For a half-space model and a fine, boundary-compatible input complex,
  `TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq_of_forall_range_subset`
  gives an enlargement keeping `C` and the interior in `M` of `φ⁻¹(|P|)` covered.
* `TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range`: without boundary, an
  injective star immersion of a complex on finitely many points of `M` whose image has `C` and
  `φ⁻¹` of the interior of `|P|` in its interior.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together triangulations, Theorems 10.5–10.6).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function Filter AbstractSimplicialComplex TauCeti.SetLike
open _root_.PreAbstractSimplicialComplex (SimplicialMap mem_map_iff)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (realizationMap_ofMapLE_faceInclusion_comap)
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance high] Classical.decEq

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {K : AbstractSimplicialComplex ι} {x₀ : M}

namespace ChartStep

/-- **Rectilinearity over the chart.** If `G` is linear in the chart on every closed simplex of
`K` whose image meets `φ⁻¹(A)`, then `G` read on the part `chartComplex I G x₀` of `K` over the
chart is linear in the chart on every closed simplex whose chart image meets `A`. -/
private theorem eq_sum_of_forall_face {G : Realization K → M} {A : Set E}
    (hlin : ∀ ρ : Face K,
      (∃ z, G (faceInclusion K ρ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' A) →
      ∀ z : StandardSimplex ρ.val, G (faceInclusion K ρ z) ∈ (extChartAt I x₀).source ∧
        extChartAt I x₀ (G (faceInclusion K ρ z)) =
          ∑ a : ρ.val, z.val a • extChartAt I x₀ (G (vertex K a)))
    (σ : Face (chartComplex I G x₀))
    (hσ : ∃ z, extChartAt I x₀ (G ((SimplicialMap.ofMapLE
      (Function.Embedding.subtype (· ∈ chartVertices I G x₀))
      (map_chartComplex_le (Function.Embedding.coe_subtype _))).realizationMap
        (faceInclusion _ σ z))) ∈ A)
    (w : StandardSimplex σ.val) :
    extChartAt I x₀ (G ((SimplicialMap.ofMapLE
      (Function.Embedding.subtype (· ∈ chartVertices I G x₀))
      (map_chartComplex_le (Function.Embedding.coe_subtype _))).realizationMap
        (faceInclusion _ σ w))) =
      ∑ a : σ.val, w.val a • extChartAt I x₀ (G ((SimplicialMap.ofMapLE
        (Function.Embedding.subtype (· ∈ chartVertices I G x₀))
        (map_chartComplex_le (Function.Embedding.coe_subtype _))).realizationMap
          (vertex _ a))) := by
  set e := Function.Embedding.subtype (· ∈ chartVertices I G x₀)
  have hle : (chartComplex I G x₀).toPreAbstractSimplicialComplex.map e ≤
      K.toPreAbstractSimplicialComplex := map_chartComplex_le (Function.Embedding.coe_subtype _)
  set j := (SimplicialMap.ofMapLE e hle).realizationMap
  have hρK : σ.val.image e ∈ K := hle (mem_map_iff.mpr ⟨σ.val, σ.property, rfl⟩)
  -- Points of the closed simplex of `σ` are pulled back from the closed simplex of its image.
  have hj (z : StandardSimplex (σ.val.image e)) :
      j (faceInclusion _ σ (StandardSimplex.comap z)) = faceInclusion K ⟨_, hρK⟩ z :=
    realizationMap_ofMapLE_faceInclusion_comap hle σ.property z
  obtain ⟨z₀, hz₀⟩ := hσ
  rw [← StandardSimplex.comap_map z₀ e, hj] at hz₀
  have hlin' := hlin ⟨_, hρK⟩ ⟨_, by
    rw [← hj]
    exact apply_realizationMap_chartComplex_mem_extChartAt_source
      (Function.Embedding.coe_subtype _) _, hz₀⟩
  obtain ⟨z, rfl⟩ : ∃ z, StandardSimplex.comap z = w := ⟨_, StandardSimplex.comap_map w e⟩
  rw [hj, (hlin' z).2]
  -- Reindex the sum along the relabelling `e`.
  have hv (a : chartVertices I G x₀) : j (vertex _ a) = vertex K (e a) :=
    (SimplicialMap.realizationMap_vertex _ a).trans
      (congrArg (vertex K) (congrFun (SimplicialMap.coe_ofMapLE _ _) a))
  rw [StandardSimplex.sum_image_smul_eq_sum_comap_smul z fun b => extChartAt I x₀ (G (vertex K b))]
  simp only [hv]

/-- A complex whose faces all come from two complexes with finitely many faces, relabelled into
it, has finitely many vertices. -/
private theorem finite_of_forall_mem {V F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] {J : Geometry.SimplicialComplex ℝ F₁}
    {N : Geometry.SimplicialComplex ℝ F₂} (hJ : J.faces.Finite) (hN : N.faces.Finite)
    {K'' : AbstractSimplicialComplex V} {_ : DecidableEq V}
    {fJ : SimplicialMap J.vertexScheme.toPreAbstractSimplicialComplex
      K''.toPreAbstractSimplicialComplex}
    {fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
      K''.toPreAbstractSimplicialComplex}
    (hK'' : ∀ σ ∈ K'', σ ∈ J.vertexScheme.toPreAbstractSimplicialComplex.map fJ ∨
      σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN) : Finite V := by
  have : Finite J.vertices := (Geometry.SimplicialComplex.finite_vertices hJ).to_subtype
  have : Finite N.vertices := (Geometry.SimplicialComplex.finite_vertices hN).to_subtype
  refine Set.finite_univ_iff.mp (((finite_range fJ).union (finite_range fN)).subset
    fun v _ => ?_)
  rcases hK'' {v} (K''.singleton_mem v) with h | h <;>
  · obtain ⟨u, -, hu⟩ := _root_.PreAbstractSimplicialComplex.singleton_mem_map_iff.mp h
    first
    | exact Or.inl ⟨u, hu⟩
    | exact Or.inr ⟨u, hu⟩

end ChartStep

open ChartStep

variable {f : Realization K → M}

/-- **One chart step of the construction of a smooth triangulation.** Let `f` be an injective `Cⁿ`
star immersion, `1 ≤ n`, of a complex `K` on a finite vertex type into a `Cⁿ` manifold modelled on
a finite-dimensional real normed space, and let `φ` be the extended chart at `x₀`. Let `P` be a
finite geometric complex in the chart target, `U` an open neighbourhood of `|P|` whose intersection
with the model range lies in the chart target, and suppose that every closed simplex of `K` whose
image meets `φ⁻¹(U)` is mapped into the chart source. Let `ε > 0`. For all sufficiently large `k`
there are a map `G` on the
`k`-th edgewise subdivision of `K` and an injective `C^(min n ∞)` star immersion `H` of a complex
on finitely many points of `M` such that, where `π` is the canonical map onto `|K|`,

* `G` is an injective `C^(min n ∞)` star immersion;
* at every point which `f ∘ π` sends into the chart source, `G` lands in the chart source, within
  `ε` of `f ∘ π` read in the chart;
* `G` agrees with `f ∘ π` at every point that `f ∘ π` sends outside `φ⁻¹(U)`;
* the image of `H` is `G(|K'|) ∪ φ⁻¹(|P|)`.

The same `G` keeps every set read by the chart as a convex set, under the carrier-simplex
hypothesis of the rectification theorem. In particular, for a half-space model whose chart reads
the boundary as a hyperplane, it keeps boundary points when `f` meets the boundary in whole
closed simplices. -/
theorem IsStarMImmersion.eventually_exists_isStarMImmersion_range_eq_union [Finite ι]
    [LinearOrder ι] [FiniteDimensional ℝ E] [IsManifold I n M] (h : IsStarMImmersion I n f)
    (hn : 1 ≤ n) (hf : Injective f) {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    {U : Set E} (hU : IsOpen U) (hPU : P.space ⊆ U ∩ range I)
    (hUt : U ∩ range I ⊆ (extChartAt I x₀).target)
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
      (∀ (T : Set M) (S : Set E), Convex ℝ S →
        (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S) →
        (∀ x x' : Realization K,
          f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → f x ∈ T →
            x'.val.support ⊆ x.val.support → f x' ∈ T) →
        ∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∈ T → G x ∈ T) ∧
      ∃ (V : Set M) (K'' : AbstractSimplicialComplex V) (H : Realization K'' → M),
        Finite V ∧ IsStarMImmersion I (min n ∞) H ∧ Injective H ∧
        range H = range G ∪ (extChartAt I x₀).symm '' P.space := by
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold I (min n ∞) M := IsManifold.of_le (min_le_left _ _)
  filter_upwards [h.eventually_exists_isStarMImmersion_and_injective_and_eq_sum hn hf
    (Geometry.SimplicialComplex.isCompact_space_of_finite hP) hU
    (hPU.trans inter_subset_left) hUt
    hfine hε]
    with k ⟨G, hG, hGi, hclose, hout, hlin, hconv⟩
  -- Every closed simplex whose image meets `φ⁻¹(|P|)` lies over the chart.
  have hcov (σ : Face (K.edgewiseSubdivision k))
      (hσ : ∃ z, G (faceInclusion _ σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) :
      σ.val ∈ (chartComplex I G x₀).toPreAbstractSimplicialComplex.map
        (Function.Embedding.subtype (· ∈ chartVertices I G x₀)) := by
    refine (mem_map_chartComplex_iff (Function.Embedding.coe_subtype _)).mpr
      ⟨σ.property, fun x hx => ?_⟩
    obtain ⟨w, rfl⟩ := (mem_range_faceInclusion_iff _ σ x).mpr hx
    exact (hlin σ hσ w).1
  obtain ⟨J, -, hJf, N, V, K'', fJ, fN, H, hNf, -, -, -, -, hK'', hH, hHi, -, -, hHr⟩ :=
    hG.exists_isStarMImmersion_comp_eq_and_range_eq_union hGi
      (map_chartComplex_le (Function.Embedding.coe_subtype _))
      (apply_realizationMap_chartComplex_mem_extChartAt_source (Function.Embedding.coe_subtype _))
      hP (hPU.trans hUt) hcov (eq_sum_of_forall_face hlin)
  exact ⟨G, hG, hGi, hclose, hout, hconv, V, K'', H,
    finite_of_forall_mem hJf hNf hK'', hH, hHi, hHr⟩

/-- **One half-space chart step keeps the covered region.** Let `f` be an injective `Cⁿ` star
immersion of a complex with finitely many vertices into a Hausdorff manifold whose model range is
`{y | c ≤ ℓ y}` for a continuous linear functional `ℓ`. The functional may be zero, in which
case the model range is the whole space and `M` has no boundary. Let `P` be a finite polyhedron
in the chart target, and `U` a bounded
open neighbourhood of it whose closure, within the model range, lies in the chart target. If
every closed simplex meeting the inverse chart image of `U` is mapped into the chart source,
and `f` sends the closed carrier simplex of each point mapped into the boundary over `U` to the
boundary, then one can enlarge the embedded complex to cover the interior of the inverse chart
image of `P` while keeping any prescribed compact subset `C` of the interior of the old image
covered. -/
theorem
  IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq_of_forall_range_subset
    [Finite ι] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I n M]
    (h : IsStarMImmersion I n f) (hn : 1 ≤ n) (hf : Injective f)
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hI : range I = {y | c ≤ ℓ y})
    {C : Set M} (hC : IsCompact C) (hCf : C ⊆ interior (range f))
    {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    {U : Set E} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPU : P.space ⊆ U ∩ range I)
    (hUt : closure U ∩ range I ⊆ (extChartAt I x₀).target)
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    (hfbd : ∀ x x' : Realization K,
      f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U →
      f x ∈ I.boundary M → x'.val.support ⊆ x.val.support → f x' ∈ I.boundary M) :
    ∃ (V : Set M) (K' : AbstractSimplicialComplex V) (F : Realization K' → M),
      Finite V ∧ IsStarMImmersion I (min n ∞) F ∧ Injective F ∧
        C ∪ interior ((extChartAt I x₀).symm '' P.space) ⊆ interior (range F) := by
  set φ := extChartAt I x₀
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have : CompactSpace (Realization K) := K.compactSpace_realization_of_finite_faces (Set.toFinite _)
  -- Only the part of the perturbation support within the model range matters.
  obtain ⟨ε, hε, hcover⟩ := exists_pos_forall_subset_interior_range_of_range_eq hI x₀
    (h.continuous.isClosedEmbedding hf).isInducing hC hCf
    (hUb.isCompact_closure.inter_right I.isClosed_range) hUt
  obtain ⟨k, ⟨G, hG, -, hclose, hout, hconv, V, K', F, hV, hF, hFi, hFr⟩, hk⟩ :=
    ((h.eventually_exists_isStarMImmersion_range_eq_union hn hf hP hU hPU
      ((inter_subset_inter_left _ subset_closure).trans hUt) hfine hε).and
        (eventually_ne_atTop 0)).exists
  -- Rectification keeps the boundary; for a proper half-space it reads as `ℓ = c`.
  have hbd : ∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∈ I.boundary M →
      G x ∈ I.boundary M := by
    by_cases hℓ : ℓ = 0
    · obtain ⟨y, hy⟩ := I.nonempty_interior
      have hc : c ≤ 0 := by simpa [hI, hℓ] using (interior_subset hy : y ∈ range I)
      have : I.Boundaryless := ⟨by rw [hI, hℓ]; simp [hc]⟩
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
    · exact hconv (I.boundary M) {y | ℓ y = c}
        (convex_hyperplane ℓ.toLinearMap.isLinear c)
        (fun y hy => I.mem_boundary_iff_extChartAt_eq_of_range_eq hℓ hI hy) hfbd
  set e := edgewiseSubdivisionRealizationHomeomorph K hk
  have he (x) : edgewiseSubdivisionRealizationMap K k (e.symm x) = x := by
    rw [← edgewiseSubdivisionRealizationHomeomorph_apply hk, Homeomorph.apply_symm_apply]
  have hCG := hcover (G ∘ e.symm) (hG.continuous.comp e.symm.continuous)
    (fun x hx => by simpa only [comp_apply, he] using hclose (e.symm x) (by rwa [he]))
    (fun x hx => by
      simpa only [comp_apply, he] using hout (e.symm x) fun hx' => hx (by
        rw [he] at hx'
        exact ⟨hx'.1, subset_closure hx'.2,
          extChartAt_target_subset_range x₀ (φ.map_source hx'.1)⟩))
    (fun x hx => hbd (e.symm x) (by rwa [he]))
  rw [e.symm.surjective.range_comp] at hCG
  refine ⟨V, K', F, hV, hF, hFi, union_subset
    (hCG.trans (interior_mono (hFr ▸ subset_union_left))) ?_⟩
  exact interior_mono (hFr ▸ subset_union_right)

/-- **One chart step keeps the covered region**, for a complex that is already fine. Let `M` be a
Hausdorff `Cⁿ` manifold without boundary modelled on a finite-dimensional real normed space, `f` an
injective `Cⁿ` star immersion, `1 ≤ n`, of a complex `K` on a finite vertex type into `M`, and `C`
a compact set in the interior of the image of `f`. Let `φ` be the extended chart at `x₀`, `P` a
finite geometric complex, and `U` a bounded open neighbourhood of `|P|` whose closure lies in the
chart target, and suppose that every closed simplex of `K` whose image meets `φ⁻¹(U)` is mapped
into the chart source. Then there is an injective `C^(min n ∞)` star immersion `H` of a complex on
finitely many points of `M` whose image has in its interior both `C` and `φ⁻¹` of the interior of
`|P|`. The public form, without the fineness hypothesis, is
`TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range`. -/
private theorem
    IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_forall_range_subset
    [Finite ι] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I n M]
    (h : IsStarMImmersion I n f) (hn : 1 ≤ n) (hf : Injective f) {C : Set M} (hC : IsCompact C)
    (hCf : C ⊆ interior (range f)) {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    {U : Set E} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPU : P.space ⊆ U)
    (hUt : closure U ⊆ (extChartAt I x₀).target)
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source) :
    ∃ (V : Set M) (K'' : AbstractSimplicialComplex V) (H : Realization K'' → M),
      Finite V ∧ IsStarMImmersion I (min n ∞) H ∧ Injective H ∧
      C ∪ (extChartAt I x₀).symm '' interior P.space ⊆ interior (range H) := by
  set φ := extChartAt I x₀
  obtain ⟨V, K'', H, hV, hH, hHi, hcover⟩ :=
    h.exists_isStarMImmersion_subset_interior_range_of_range_eq_of_forall_range_subset hn hf
      (ℓ := 0) (c := 0) (by simp [I.range_eq_univ]) hC hCf hP hU hUb
      (by simpa only [I.range_eq_univ, inter_univ] using hPU)
      (inter_subset_left.trans hUt) hfine
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  refine ⟨V, K'', H, hV, hH, hHi, (union_subset_union_right _ ?_).trans hcover⟩
  -- `φ⁻¹` of the interior of `|P|` is open inside the inverse chart image of `|P|`.
  have hPt : interior P.space ⊆ φ.target :=
    interior_subset.trans (hPU.trans (subset_closure.trans hUt))
  refine interior_maximal (image_mono interior_subset) ?_
  rw [φ.symm_image_eq_source_inter_preimage hPt]
  exact isOpen_extChartAt_preimage' x₀ isOpen_interior

/-- **One chart step keeps the covered region.** Let `M` be a Hausdorff `Cⁿ` manifold without
boundary modelled on a finite-dimensional real normed space, `f` an injective `Cⁿ` star immersion,
`1 ≤ n`, of a complex `K` on a finite vertex type into `M`, and `C` a compact set in the interior
of the image of `f`. Let `φ` be the extended chart at `x₀` and `P` a finite geometric complex
whose space lies in the chart target. Then there is an injective `C^(min n ∞)` star immersion `H`
of a complex on finitely many points of `M` whose image has in its interior both `C` and `φ⁻¹` of
the interior of `|P|`. -/
theorem IsStarMImmersion.exists_isStarMImmersion_subset_interior_range [Finite ι]
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I n M]
    (h : IsStarMImmersion I n f) (hn : 1 ≤ n) (hf : Injective f) {C : Set M} (hC : IsCompact C)
    (hCf : C ⊆ interior (range f)) {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    (hPt : P.space ⊆ (extChartAt I x₀).target) :
    ∃ (V : Set M) (K'' : AbstractSimplicialComplex V) (H : Realization K'' → M),
      Finite V ∧ IsStarMImmersion I (min n ∞) H ∧ Injective H ∧
      C ∪ (extChartAt I x₀).symm '' interior P.space ⊆ interior (range H) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  -- A bounded open neighbourhood `U` of `|P|` whose closure lies in the chart target.
  obtain ⟨L, hL, hPL, hLt⟩ := exists_compact_between
    (Geometry.SimplicialComplex.isCompact_space_of_finite hP) (isOpen_extChartAt_target x₀) hPt
  have hUb : Bornology.IsBounded (interior L) := hL.isBounded.subset interior_subset
  have hUt : closure (interior L) ⊆ (extChartAt I x₀).target :=
    (closure_minimal interior_subset hL.isClosed).trans hLt
  set φ := extChartAt I x₀
  -- Edgewise subdivision needs an order on the vertices; any one will do.
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  -- The points of the chart source read in `closure U` form a closed set.
  have hD := hUb.isCompact_closure.isClosed_extChartAt_source_inter_preimage x₀ hUt
  -- On a fine edgewise subdivision, closed simplices meeting that set lie in the chart source.
  obtain ⟨k, hk, hk0⟩ := ((eventually_forall_range_subset_edgewiseSubdivision_of_mem
    (toFinite K.faces) (hD.preimage h.continuous)
    ((isOpen_extChartAt_source x₀).preimage h.continuous) (preimage_mono inter_subset_left)).and
      (eventually_ne_atTop 0)).exists
  -- Read on the subdivision, `f` keeps its image and satisfies the fineness hypothesis.
  refine IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_forall_range_subset
    (h.comp_edgewiseSubdivisionRealizationMap k) hn
    (hf.comp edgewiseSubdivisionRealizationMap_injective) hC
    (by rwa [(edgewiseSubdivisionRealizationMap_surjective hk0).range_comp]) hP isOpen_interior hUb
    hPL hUt fun σ ⟨z, hzs, hzU⟩ => ?_
  rw [comp_assoc, range_comp]
  exact image_subset_iff.mpr (hk σ z ⟨hzs, subset_closure hzU⟩)

end TauCeti
