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
`φ⁻¹(|P|)`, which can contain boundary points. When `M` has no boundary, this is the
zero-functional case `ℓ = 0`, `c = 0`.

## The boundary invariant

To iterate the step, the enlarged complex must again meet the boundary in whole closed simplices.
The invariant carried along is stronger: `f` sends a point to the boundary exactly when it sends
every vertex of its carrier there, so that the preimage of the boundary is the realization of the
full subcomplex on the boundary vertices. The one-way condition is not enough, since secant maps do
not respect it: an arch over a boundary edge meets the boundary only at its two vertices, while its
secant map lies in the boundary. Under the invariant the rectification meets the boundary exactly
where `f ∘ π` does; maps linear on simplices, such as subdivision maps, and complexes rectilinear
in the chart satisfy it automatically, and gluing preserves it. So the enlarged complex satisfies
it again.

The public form of the step without a fineness hypothesis,
`TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq`, first
chooses a bounded open neighbourhood `U` of `|P|` whose closure, in the model range, lies in the
chart target, and then passes to a fine edgewise subdivision of `K`, on which every closed simplex
whose image meets `φ⁻¹(U)` is mapped into the chart source. The resulting complex covers `C` and
the interior of `φ⁻¹(|P|)`, and satisfies the boundary invariant. This is what the induction over
a finite cover of a compact manifold by chart polyhedra preserves.

## Keeping a subcomplex away from the chart

In the construction of a smooth triangulation of a non-compact manifold (Munkres, proof of
Theorem 10.6), infinitely many chart steps are made, and the embedded complexes must stabilize
near every point, so a step may change the complex only near its chart. Let `L` and `B` be
relabelled into `K` with no vertex in common, where `f` maps `|L|` into the chart source and every
closed simplex whose image meets `φ⁻¹(U)` comes from `L`. The localized rectification
`TauCeti.IsStarMImmersion.exists_isStarMImmersion_and_injective_and_eq_sum_of_disjoint` gives a
finite subdivision `J` of `K` keeping `B`, and a perturbation `G` on it equal to `f` on `B`. The
localized extension
`TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_eq_and_range_eq_union_of_disjoint` is then
applied along the part of `J` over the chart away from `B`: the restriction of
`TauCeti.chartComplex I G x₀` to the vertices not on `B`. It contains every closed simplex of `J`
meeting `φ⁻¹(|P|)`, since such a simplex lies in a closed simplex of `K` meeting `φ⁻¹(U)`, which
comes from `L`, and the vertices of `L` are not those of `B`. So `B` survives both steps as
literally the same simplices with the same map
(`TauCeti.IsStarMImmersion.exists_isStarMImmersion_range_eq_union_of_disjoint`). In the half-space
form, the new complex again keeps any compact set `C` covered and satisfies the boundary invariant,
and its image leaves the old one only at points read in the chart within a prescribed `δ > 0` of `U`
(`TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq_of_disjoint`).

## Main results

* `TauCeti.IsStarMImmersion.eventually_exists_isStarMImmersion_range_eq_union`: on every fine
  edgewise subdivision, a perturbation `G` of `f` supported near `φ⁻¹(|P|)` and an injective star
  immersion of a complex on finitely many points of `M` with image `G(|K'|) ∪ φ⁻¹(|P|)`, which
  meets every set read in the chart as a supporting hyperplane of the chart target in a full
  subcomplex when `f` does.
* For a half-space model and a fine, boundary-compatible input complex,
  `TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq_of_forall_range_subset`
  gives an enlargement keeping `C` and the interior in `M` of `φ⁻¹(|P|)` covered, and keeping the
  boundary invariant.
* `TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq`: for a
  half-space model, the same without the fineness hypothesis, for an input complex with the
  boundary invariant.
* `TauCeti.IsStarMImmersion.exists_isStarMImmersion_range_eq_union_of_disjoint`: the chart step
  on a finite subdivision which leaves unchanged, with the same map, a relabelled subcomplex with
  no vertex in common with the part of the complex near the chart.
* `TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq_of_disjoint`:
  for a half-space model, the same step keeping the covered region and the boundary invariant,
  and adding to the old image only points read in the chart near `U`.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together triangulations, Theorems 10.5–10.6, Theorem 10.6 for the
  non-compact case).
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

/-- **Rectilinearity over the chart.** Let `L` be relabelled into `K` along `e`, through
`j : |L| → |K|`, with `G ∘ j` landing in the chart source. If `G` is linear in the chart on every
closed simplex of `K` whose image meets `φ⁻¹(A)`, then `G ∘ j` is linear in the chart on every
closed simplex of `L` whose chart image meets `A`. -/
private theorem eq_sum_of_forall_face {G : Realization K → M} {A : Set E}
    (hlin : ∀ ρ : Face K,
      (∃ z, G (faceInclusion K ρ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' A) →
      ∀ z : StandardSimplex ρ.val, G (faceInclusion K ρ z) ∈ (extChartAt I x₀).source ∧
        extChartAt I x₀ (G (faceInclusion K ρ z)) =
          ∑ a : ρ.val, z.val a • extChartAt I x₀ (G (vertex K a)))
    {κ : Type*} {L : AbstractSimplicialComplex κ} {e : κ ↪ ι}
    {hle : L.toPreAbstractSimplicialComplex.map e ≤ K.toPreAbstractSimplicialComplex}
    (hsrc : ∀ y, G ((SimplicialMap.ofMapLE e hle).realizationMap y) ∈ (extChartAt I x₀).source)
    (σ : Face L)
    (hσ : ∃ z, extChartAt I x₀ (G ((SimplicialMap.ofMapLE e hle).realizationMap
      (faceInclusion _ σ z))) ∈ A)
    (w : StandardSimplex σ.val) :
    extChartAt I x₀ (G ((SimplicialMap.ofMapLE e hle).realizationMap (faceInclusion _ σ w))) =
      ∑ a : σ.val, w.val a •
        extChartAt I x₀ (G ((SimplicialMap.ofMapLE e hle).realizationMap (vertex _ a))) := by
  set j := (SimplicialMap.ofMapLE e hle).realizationMap
  have hρK : σ.val.image e ∈ K := hle (mem_map_iff.mpr ⟨σ.val, σ.property, rfl⟩)
  -- Points of the closed simplex of `σ` are pulled back from the closed simplex of its image.
  have hj (z : StandardSimplex (σ.val.image e)) :
      j (faceInclusion _ σ (StandardSimplex.comap z)) = faceInclusion K ⟨_, hρK⟩ z :=
    realizationMap_ofMapLE_faceInclusion_comap hle σ.property z
  obtain ⟨z₀, hz₀⟩ := hσ
  rw [← StandardSimplex.comap_map z₀ e, hj] at hz₀
  have hlin' := hlin ⟨_, hρK⟩ ⟨_, by rw [← hj]; exact hsrc _, hz₀⟩
  obtain ⟨z, rfl⟩ : ∃ z, StandardSimplex.comap z = w := ⟨_, StandardSimplex.comap_map w e⟩
  rw [hj, (hlin' z).2]
  -- Reindex the sum along the relabelling `e`.
  have hv (a : κ) : j (vertex _ a) = vertex K (e a) :=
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

/-- **The part over the chart inside a set of vertices.** Restricting `chartComplex I G x₀` to the
vertices in `t` gives a complex relabelled into `K`, whose realization `G` maps into the chart
source, and which contains every face of `K` over the chart with all its vertices in `t`. -/
private theorem exists_map_restrict_chartComplex_le (G : Realization K → M) (t : Set ι) :
    ∃ hle : ((chartComplex I G x₀).restrict {v | v.val ∈ t}).toPreAbstractSimplicialComplex.map
        ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)) ≤
      K.toPreAbstractSimplicialComplex,
      (∀ y, G ((SimplicialMap.ofMapLE _ hle).realizationMap y) ∈ (extChartAt I x₀).source) ∧
      ∀ σ ∈ (chartComplex I G x₀).toPreAbstractSimplicialComplex.map
          (Function.Embedding.subtype (· ∈ chartVertices I G x₀)), (σ : Set ι) ⊆ t →
        σ ∈ ((chartComplex I G x₀).restrict {v | v.val ∈ t}).toPreAbstractSimplicialComplex.map
          ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)) := by
  set c := SimplicialMap.ofMapLE (Function.Embedding.subtype (· ∈ chartVertices I G x₀))
    (map_chartComplex_le (Function.Embedding.coe_subtype _))
  have hres : ((chartComplex I G x₀).restrict {v | v.val ∈ t}).toPreAbstractSimplicialComplex.map
      Subtype.val ≤ (chartComplex I G x₀).toPreAbstractSimplicialComplex :=
    fun σ hσ => (((chartComplex I G x₀).mem_map_restrict_iff _ σ).mp hσ).1
  have he : ⇑((Function.Embedding.subtype _).trans (Function.Embedding.subtype _) :
      {v : chartVertices I G x₀ | v.val ∈ t} ↪ ι) = c ∘ Subtype.val := by
    rw [Function.Embedding.coe_trans, SimplicialMap.coe_ofMapLE]
    rfl
  have hle : ((chartComplex I G x₀).restrict {v | v.val ∈ t}).toPreAbstractSimplicialComplex.map
      ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)) ≤
        K.toPreAbstractSimplicialComplex := by
    rw [he, ← SimplicialMap.coe_ofMapLE _ hres, ← SimplicialMap.coe_comp]
    exact (c.comp _).map_le
  refine ⟨hle, fun y => ?_, fun σ hσ hσt => ?_⟩
  · rw [SimplicialMap.realizationMap_ofMapLE_of_eq_comp c hres he hle, comp_apply]
    exact apply_realizationMap_chartComplex_mem_extChartAt_source
      (Function.Embedding.coe_subtype _) _
  · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
    rw [he, ← _root_.PreAbstractSimplicialComplex.map_map]
    exact mem_map_iff.mpr ⟨τ, ((chartComplex I G x₀).mem_map_restrict_iff _ τ).mpr
      ⟨hτ, fun v hv => hσt (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))⟩,
      by rw [SimplicialMap.coe_ofMapLE]⟩

/-- **Closed simplices near the chart miss a subcomplex away from it.** Let `e : |J| → |K|` be the
refinement homeomorphism of a finite subdivision `J` of the coordinate complex of `K`, and `G` a
map on `|J|` which agrees with `f ∘ e` wherever `f ∘ e` lands outside `φ⁻¹(U)`. Suppose every
closed simplex of `K` whose image meets `φ⁻¹(U)` comes from `L`, and `g'` sends vertices of `J` over
vertices of `K` which are not vertices of `L`. Then a closed simplex of `J` whose image under `G`
meets `φ⁻¹(A)`, for `A ⊆ U`, has no vertex in the image of `g'`. -/
private theorem subset_compl_range_of_forall_face {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    {hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K))}
    {hJf : J.faces.Finite} {f : Realization K → M} {G : Realization J.vertexScheme → M}
    {A U : Set E} (hAU : A ⊆ U)
    (hout : ∀ x, f (hJ.coordinateRealizationHomeomorph hJf x) ∉
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U →
      G x = f (hJ.coordinateRealizationHomeomorph hJf x))
    {α : Type*} {L : AbstractSimplicialComplex α} {fL : α → ι}
    (hLU : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map fL)
    {β : Type*} {fB : β → ι} (hLB : Disjoint (range fL) (range fB)) {g' : β → J.vertices}
    (hb : ∀ b, hJ.coordinateRealizationHomeomorph hJf (vertex _ (g' b)) = vertex K (fB b))
    (ρ : Face J.vertexScheme)
    (hρ : ∃ z, G (faceInclusion _ ρ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' A) :
    (ρ.val : Set J.vertices) ⊆ (range g')ᶜ := by
  obtain ⟨z, hz⟩ := hρ
  -- `f ∘ e` sends a point of the closed simplex into `φ⁻¹(U)`, since `G` does not agree with it.
  have hzU : f (hJ.coordinateRealizationHomeomorph hJf (faceInclusion _ ρ z)) ∈
      (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U := by
    by_contra hzU
    rw [hout _ hzU] at hz
    exact hzU ⟨hz.1, hAU hz.2⟩
  -- So every vertex of the closed simplex lies over a face of `L`.
  rintro v hv ⟨b, rfl⟩
  have hsupp := hJ.support_mem_of_support_subset hJf
    (P := fun x => f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) hLU ρ.property
    ((mem_range_faceInclusion_iff _ ρ _).mp ⟨z, rfl⟩) hzU (y := vertex _ (g' b))
    (by rwa [support_vertex, Finset.singleton_subset_iff])
  rw [hb, support_vertex] at hsupp
  obtain ⟨a, -, ha⟩ := _root_.PreAbstractSimplicialComplex.singleton_mem_map_iff.mp hsupp
  exact Set.disjoint_left.mp hLB ⟨a, ha⟩ ⟨b, rfl⟩

/-- A face of `K` whose closed simplex `G` maps into the chart source is a face of the part of `K`
over the chart. -/
private theorem mem_map_chartComplex_of_forall_mem_source {G : Realization K → M} (σ : Face K)
    (hσ : ∀ z : StandardSimplex σ.val, G (faceInclusion K σ z) ∈ (extChartAt I x₀).source) :
    σ.val ∈ (chartComplex I G x₀).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype (· ∈ chartVertices I G x₀)) :=
  (mem_map_chartComplex_iff (Function.Embedding.coe_subtype _)).mpr
    ⟨σ.property, fun x hx => by
      obtain ⟨w, rfl⟩ := (mem_range_faceInclusion_iff _ σ x).mpr hx
      exact hσ w⟩

omit [TopologicalSpace M] in
/-- Let `π : |K'| → |K|` be linear on simplices. If `G` meets `T` exactly where `f ∘ π` does, and
`f` meets `T` exactly at the points all of whose carrier vertices it sends into `T`, then so
does `G`. -/
private theorem iff_forall_mem_support_of_forall_iff {κ : Type*} {K' : AbstractSimplicialComplex κ}
    {π : Realization K' → Realization K}
    (hπ : ∀ x, (π x).val = K'.linearExtension (fun v => (π (vertex K' v)).val) x)
    {f : Realization K → M} {G : Realization K' → M} {T : Set M}
    (hfT : ∀ x, f x ∈ T ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ T)
    (hGf : ∀ x, G x ∈ T ↔ f (π x) ∈ T) (z : Realization K') :
    G z ∈ T ↔ ∀ a ∈ z.val.support, G (vertex K' a) ∈ T := by
  rw [hGf, iff_forall_mem_support_of_val_eq_linearExtension (P := (f · ∈ T)) hfT hπ z]
  exact forall₂_congr fun a _ => (hGf _).symm

/-- **The covered region after one half-space chart step.** Let the model have range
`{y | c ≤ ℓ y}`, and let `hcover` say that every perturbation of `f` which is `ε`-close in the
chart, supported over `closure U` within the model range, and keeps the boundary, still covers
`C`. Let `π : X → |K|` have a continuous section, and `G` be a perturbation of `f ∘ π` which is
`ε`-close in the chart, agrees with `f ∘ π` outside `φ⁻¹(U)`, and keeps every set read by the
chart as a convex set. If `f` sends the closed carrier simplex of each point that it maps into
the boundary over `U` to the boundary, then every `F` with image `G(X) ∪ φ⁻¹(A)` has both `C` and
the interior of `φ⁻¹(A)` in the interior of its image. -/
private theorem union_subset_interior_range_of_range_eq [FiniteDimensional ℝ E]
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hI : range I = {y | c ≤ ℓ y}) {f : Realization K → M} {C : Set M}
    {U : Set E} {ε : ℝ}
    (hcover : ∀ g : Realization K → M, Continuous g →
      (∀ x, f x ∈ (extChartAt I x₀).source → g x ∈ (extChartAt I x₀).source ∧
        ‖extChartAt I x₀ (g x) - extChartAt I x₀ (f x)‖ < ε) →
      (∀ x, f x ∉ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' (closure U ∩ range I) →
        g x = f x) →
      (∀ x, f x ∈ I.boundary M → g x ∈ I.boundary M) → C ⊆ interior (range g))
    {X : Type*} [TopologicalSpace X] {π : X → Realization K} {s : Realization K → X}
    (hs : Continuous s) (hπs : ∀ x, π (s x) = x) {G : X → M} (hG : Continuous G)
    (hclose : ∀ x, f (π x) ∈ (extChartAt I x₀).source →
      G x ∈ (extChartAt I x₀).source ∧
        ‖extChartAt I x₀ (G x) - extChartAt I x₀ (f (π x))‖ < ε)
    (hout : ∀ x, f (π x) ∉ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → G x = f (π x))
    (hconv : ∀ (T : Set M) (S : Set E), Convex ℝ S →
      (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S) →
      (∀ x x' : Realization K,
        f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → f x ∈ T →
          x'.val.support ⊆ x.val.support → f x' ∈ T) →
      ∀ x, f (π x) ∈ T → G x ∈ T)
    (hfbd : ∀ x x' : Realization K,
      f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U →
      f x ∈ I.boundary M → x'.val.support ⊆ x.val.support → f x' ∈ I.boundary M)
    {A : Set E} {V : Type*} {F : V → M} (hFr : range F = range G ∪ (extChartAt I x₀).symm '' A) :
    C ∪ interior ((extChartAt I x₀).symm '' A) ⊆ interior (range F) := by
  -- Rectification keeps the boundary; for a proper half-space it reads as `ℓ = c`.
  have hbd : ∀ x, f (π x) ∈ I.boundary M → G x ∈ I.boundary M := by
    by_cases hℓ : ℓ = 0
    · simp [I.boundary_eq_empty_of_range_eq (M := M) hI hℓ]
    · exact hconv (I.boundary M) {y | ℓ y = c} (convex_hyperplane ℓ.toLinearMap.isLinear c)
        (fun y hy => I.mem_boundary_iff_extChartAt_eq_of_range_eq hℓ hI hy) hfbd
  have hCG := hcover (G ∘ s) (hG.comp hs)
    (fun x hx => by simpa only [comp_apply, hπs] using hclose (s x) (by rwa [hπs]))
    (fun x hx => by
      simpa only [comp_apply, hπs] using hout (s x) fun hx' => hx (by
        rw [hπs] at hx'
        exact ⟨hx'.1, subset_closure hx'.2,
          extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx'.1)⟩))
    (fun x hx => hbd (s x) (by rwa [hπs]))
  exact union_subset ((hCG.trans (interior_mono (range_comp_subset_range s G))).trans
      (interior_mono (hFr ▸ subset_union_left)))
    (interior_mono (hFr ▸ subset_union_right))

/-- **The boundary invariant after one half-space chart step.** Let the model have range
`{y | c ≤ ℓ y}`, and let `F` meet every set `T` with property `Q`, read in the chart as a
hyperplane `ℓ = c` bounding a half-space that contains the chart target, exactly at the points all
of whose carrier vertices it sends into `T`. If the boundary has property `Q`, then `F` meets the
boundary exactly at the points all of whose carrier vertices it sends to the boundary. -/
private theorem iff_forall_mem_boundary_of_range_eq [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ}
    {c : ℝ}
    (hI : range I = {y | c ≤ ℓ y}) {Q : Set M → Prop} {F : Realization K → M}
    (hFT : ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
      (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) → Q T →
      ∀ x, F x ∈ T ↔ ∀ v ∈ x.val.support, F (vertex K v) ∈ T)
    (hQ : Q (I.boundary M)) (x : Realization K) :
    F x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, F (vertex K v) ∈ I.boundary M := by
  by_cases hℓ : ℓ = 0
  · have hbd₀ := I.boundary_eq_empty_of_range_eq (M := M) hI hℓ
    obtain ⟨v, hv⟩ := support_nonempty K x
    exact iff_of_false (by simp [hbd₀]) fun hv' => by simpa [hbd₀] using hv' v hv
  · exact hFT (I.boundary M) ℓ c
      (fun w hw => by simpa [hI] using extChartAt_target_subset_range x₀ hw)
      (fun y hy => I.mem_boundary_iff_extChartAt_eq_of_range_eq hℓ hI hy) hQ x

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
closed simplices. Moreover, if `f` meets a set `T`, read in the chart as the hyperplane `ℓ = c`
bounding a half-space that contains the chart target, exactly at the points all of whose carrier
vertices it sends into `T`, then so does `H`. -/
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
        range H = range G ∪ (extChartAt I x₀).symm '' P.space ∧
        ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
          (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) →
          (∀ x, f x ∈ T ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ T) →
          ∀ x, H x ∈ T ↔ ∀ v ∈ x.val.support, H (vertex K'' v) ∈ T := by
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold I (min n ∞) M := IsManifold.of_le (min_le_left _ _)
  filter_upwards [h.eventually_exists_isStarMImmersion_and_injective_and_eq_sum hn hf
    (Geometry.SimplicialComplex.isCompact_space_of_finite hP) hU
    (hPU.trans inter_subset_left) hUt
    hfine hε]
    with k ⟨G, hG, hGi, hclose, hout, hlin, hconv, hhyp⟩
  -- Every closed simplex whose image meets `φ⁻¹(|P|)` lies over the chart.
  obtain ⟨J, -, hJf, N, V, K'', fJ, fN, H, hNf, -, -, -, -, hK'', hH, hHi, -, -, hHr, hHT⟩ :=
    hG.exists_isStarMImmersion_comp_eq_and_range_eq_union hGi
      (map_chartComplex_le (Function.Embedding.coe_subtype _))
      (apply_realizationMap_chartComplex_mem_extChartAt_source (Function.Embedding.coe_subtype _))
      hP (hPU.trans hUt)
      (fun σ hσ => mem_map_chartComplex_of_forall_mem_source σ fun w => (hlin σ hσ w).1)
      (eq_sum_of_forall_face hlin (apply_realizationMap_chartComplex_mem_extChartAt_source
        (Function.Embedding.coe_subtype _)))
  refine ⟨G, hG, hGi, hclose, hout, hconv, V, K'', H,
    finite_of_forall_mem hJf hNf hK'', hH, hHi, hHr, fun T ℓ c hℓ hTℓ hfT => hHT T ℓ c hℓ hTℓ
      -- `G` meets `T` exactly where `f ∘ π` does, so exactly on its faces with all vertices in `T`.
      (iff_forall_mem_support_of_forall_iff val_edgewiseSubdivisionRealizationMap_eq_linearExtension
        hfT (hhyp T ℓ c hℓ hTℓ fun x _ => hfT x))⟩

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
covered. If moreover `f` sends a point to the boundary exactly when it sends every vertex of its
carrier there, then so does the enlarged complex. -/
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
        C ∪ interior ((extChartAt I x₀).symm '' P.space) ⊆ interior (range F) ∧
        ((∀ x, f x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ I.boundary M) →
          ∀ x, F x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, F (vertex K' v) ∈ I.boundary M) := by
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have : CompactSpace (Realization K) := K.compactSpace_realization_of_finite_faces (Set.toFinite _)
  -- Only the part of the perturbation support within the model range matters.
  obtain ⟨ε, hε, hcover⟩ := exists_pos_forall_subset_interior_range_of_range_eq hI x₀
    (h.continuous.isClosedEmbedding hf).isInducing hC hCf
    (hUb.isCompact_closure.inter_right I.isClosed_range) hUt
  obtain ⟨k, ⟨G, hG, -, hclose, hout, hconv, V, K', F, hV, hF, hFi, hFr, hFT⟩, hk⟩ :=
    ((h.eventually_exists_isStarMImmersion_range_eq_union hn hf hP hU hPU
      ((inter_subset_inter_left _ subset_closure).trans hUt) hfine hε).and
        (eventually_ne_atTop 0)).exists
  set e := edgewiseSubdivisionRealizationHomeomorph K hk
  have he (x) : edgewiseSubdivisionRealizationMap K k (e.symm x) = x := by
    rw [← edgewiseSubdivisionRealizationHomeomorph_apply hk, Homeomorph.apply_symm_apply]
  exact ⟨V, K', F, hV, hF, hFi, union_subset_interior_range_of_range_eq hI hcover
    e.symm.continuous he hG.continuous hclose hout hconv hfbd hFr,
    iff_forall_mem_boundary_of_range_eq hI hFT⟩

/-- **One half-space chart step keeps the covered region and the boundary subcomplex.** Let `M`
be a Hausdorff `Cⁿ` manifold whose model has range the closed half-space `{y | c ≤ ℓ y}` of a
finite-dimensional real normed space, for a continuous linear functional `ℓ`; for `ℓ = 0` and
`c = 0` this is a manifold without boundary. Let `f` be an injective `Cⁿ` star immersion, `1 ≤ n`,
of a complex `K` on a finite vertex type into `M` which sends a point to the boundary exactly when
it sends every vertex of its carrier there, and `C` a compact set in the interior of the image of
`f`. Let `φ` be the extended chart at `x₀` and `P` a finite geometric complex whose space lies in
the chart target. Then there is an injective `C^(min n ∞)` star immersion `F` of a complex on
finitely many points of `M`, with the same property at the boundary, whose image has in its
interior both `C` and the interior in `M` of `φ⁻¹(|P|)`. -/
theorem IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq [Finite ι]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I n M] (h : IsStarMImmersion I n f)
    (hn : 1 ≤ n) (hf : Injective f) {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hI : range I = {y | c ≤ ℓ y})
    (hfbd : ∀ x, f x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ I.boundary M)
    {C : Set M} (hC : IsCompact C) (hCf : C ⊆ interior (range f))
    {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    (hPt : P.space ⊆ (extChartAt I x₀).target) :
    ∃ (V : Set M) (K' : AbstractSimplicialComplex V) (F : Realization K' → M),
      Finite V ∧ IsStarMImmersion I (min n ∞) F ∧ Injective F ∧
        (∀ x, F x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, F (vertex K' v) ∈ I.boundary M) ∧
        C ∪ interior ((extChartAt I x₀).symm '' P.space) ⊆ interior (range F) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set φ := extChartAt I x₀
  -- The chart target is the trace on the model range of an open set `W`.
  set W := I.symm ⁻¹' (chartAt H x₀).target
  have hW : IsOpen W := (chartAt H x₀).open_target.preimage I.continuous_symm
  have hWt : W ∩ range I = φ.target := (extChartAt_target I x₀).symm
  -- A bounded open neighbourhood `U` of `|P|` whose closure, in the model range, lies in the
  -- chart target.
  obtain ⟨L, hL, hPL, hLW⟩ := exists_compact_between
    (Geometry.SimplicialComplex.isCompact_space_of_finite hP) hW
    (hPt.trans (hWt ▸ inter_subset_left))
  have hUb : Bornology.IsBounded (interior L) := hL.isBounded.subset interior_subset
  have hUt : closure (interior L) ∩ range I ⊆ φ.target := fun y hy =>
    hWt ▸ ⟨hLW (closure_minimal interior_subset hL.isClosed hy.1), hy.2⟩
  have hPU : P.space ⊆ interior L ∩ range I := fun y hy =>
    ⟨hPL hy, extChartAt_target_subset_range x₀ (hPt hy)⟩
  -- Edgewise subdivision needs an order on the vertices; any one will do.
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  -- The points of the chart source read in `closure U` form a closed set.
  have hD := IsCompact.isClosed_extChartAt_source_inter_preimage
    (hUb.isCompact_closure.inter_right I.isClosed_range) x₀ hUt
  -- On a fine edgewise subdivision, closed simplices meeting that set lie in the chart source.
  obtain ⟨k, hk, hk0⟩ := ((eventually_forall_range_subset_edgewiseSubdivision_of_mem
    (toFinite K.faces) (hD.preimage h.continuous)
    ((isOpen_extChartAt_source x₀).preimage h.continuous) (preimage_mono inter_subset_left)).and
      (eventually_ne_atTop 0)).exists
  -- Read on the subdivision, `f` keeps its image and meets the boundary in the same way.
  have hfπ (x : Realization (K.edgewiseSubdivision k)) :
      f (edgewiseSubdivisionRealizationMap K k x) ∈ I.boundary M ↔
        ∀ v ∈ x.val.support, f (edgewiseSubdivisionRealizationMap K k (vertex _ v)) ∈
          I.boundary M :=
    iff_forall_mem_support_of_val_eq_linearExtension (P := (f · ∈ I.boundary M)) hfbd
      val_edgewiseSubdivisionRealizationMap_eq_linearExtension x
  have hπ := h.comp_edgewiseSubdivisionRealizationMap k
  obtain ⟨V, K', F, hV, hF, hFi, hcov, hFbd⟩ :=
    hπ.exists_isStarMImmersion_subset_interior_range_of_range_eq_of_forall_range_subset hn
      (hf.comp edgewiseSubdivisionRealizationMap_injective) hI hC
      (by rwa [(edgewiseSubdivisionRealizationMap_surjective hk0).range_comp]) hP isOpen_interior
      hUb hPU hUt (fun σ ⟨z, hzs, hzU⟩ => by
        rw [comp_assoc, range_comp]
        exact image_subset_iff.mpr (hk σ z ⟨hzs, subset_closure hzU,
          extChartAt_target_subset_range x₀ (φ.map_source hzs)⟩))
      fun x x' _ hx hxx' => (hfπ x').mpr fun v hv => (hfπ x).mp hx v (hxx' hv)
  exact ⟨V, K', F, hV, hF, hFi, hFbd hfπ, hcov⟩

section Disjoint

open ChartStep

/-- **One chart step of the construction of a smooth triangulation, keeping a subcomplex away from
the chart.** Let `f` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex `K` on a finite
vertex type into a `Cⁿ` manifold modelled on a finite-dimensional real normed space, and let `φ`
be the extended chart at `x₀`. Let `P` be a finite geometric complex whose space lies in the range
of the model, `U` an open neighbourhood of `|P|` whose points in the range of the model lie in the
chart target, and `ε > 0`. Let `L` and `B` be complexes relabelled into `K` along injective vertex
maps with disjoint ranges, with realization maps `j_L` and `j_B`, such that `f ∘ j_L` lands in the
chart source and every closed simplex of `K` whose image meets `φ⁻¹(U)` is the image of a face
of `L`.

Then there are a finite geometric subdivision `J` of the coordinate complex of `K`, with
refinement homeomorphism `e : |J| → |K|`, an injective `C^(min n ∞)` star immersion `G` of `J`, and
an injective `C^(min n ∞)` star immersion `H` of a complex `K''` on finitely many points of `M`
such that

* at every point which `f ∘ e` sends into the chart source, `G` lands in the chart source, within
  `ε` of `f ∘ e` read in the chart;
* `G` agrees with `f ∘ e` at every point that `f ∘ e` sends outside `φ⁻¹(U)`;
* `G` keeps every set `T` which the chart reads as a convex set, as soon as `f` sends the closed
  carrier simplex of each point which it maps into `T ∩ φ⁻¹(U)` into `T`;
* the image of `H` is `G(|J|) ∪ φ⁻¹(|P|)`;
* `H` leaves `B` unchanged: there is an injective map `gB` from the vertices of `B` to those of
  `K''`, relabelling `B` into `K''` through `j''_B`, with `H ∘ j''_B = f ∘ j_B`, such that the
  vertices of `K''` in the image of `gB` are those that `H` sends into `f(|B|)`, and every face of
  `K''` with all its vertices in the image of `gB` is the image of a face of `B`;
* if `f` meets a set `T`, read in the chart as the hyperplane `ℓ = c` bounding a half-space that
  contains the chart target, exactly at the points all of whose carrier vertices it sends into
  `T`, then so does `H`.

This is the chart step of the construction of a smooth triangulation of a non-compact manifold
(Munkres, proof of Theorem 10.6): infinitely many steps are made, so the embedded complexes must
stabilize near every point, and each step may change the complex only near its chart. -/
theorem IsStarMImmersion.exists_isStarMImmersion_range_eq_union_of_disjoint [Finite ι]
    [FiniteDimensional ℝ E] [IsManifold I n M] (h : IsStarMImmersion I n f) (hn : 1 ≤ n)
    (hf : Injective f) {U : Set E} {α : Type*} {L : AbstractSimplicialComplex α} {fL : α ↪ ι}
    (hL : L.toPreAbstractSimplicialComplex.map fL ≤ K.toPreAbstractSimplicialComplex)
    (hLs : ∀ y, f ((SimplicialMap.ofMapLE fL hL).realizationMap y) ∈ (extChartAt I x₀).source)
    (hLU : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map fL)
    {β : Type*} {B : AbstractSimplicialComplex β} {fB : β ↪ ι}
    (hB : B.toPreAbstractSimplicialComplex.map fB ≤ K.toPreAbstractSimplicialComplex)
    (hLB : Disjoint (range fL) (range fB)) {P : Geometry.SimplicialComplex ℝ E}
    (hP : P.faces.Finite) (hU : IsOpen U) (hPU : P.space ⊆ U ∩ range I)
    (hUt : U ∩ range I ⊆ (extChartAt I x₀).target) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (G : Realization J.vertexScheme → M),
      IsStarMImmersion I (min n ∞) G ∧ Injective G ∧
      (∀ x, f (hJ.coordinateRealizationHomeomorph hJf x) ∈ (extChartAt I x₀).source →
        G x ∈ (extChartAt I x₀).source ∧
          ‖extChartAt I x₀ (G x) -
            extChartAt I x₀ (f (hJ.coordinateRealizationHomeomorph hJf x))‖ < ε) ∧
      (∀ x, f (hJ.coordinateRealizationHomeomorph hJf x) ∉
          (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U →
        G x = f (hJ.coordinateRealizationHomeomorph hJf x)) ∧
      (∀ (T : Set M) (S : Set E), Convex ℝ S →
        (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ extChartAt I x₀ y ∈ S) →
        (∀ x x' : Realization K,
          f x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U → f x ∈ T →
            x'.val.support ⊆ x.val.support → f x' ∈ T) →
        ∀ x, f (hJ.coordinateRealizationHomeomorph hJf x) ∈ T → G x ∈ T) ∧
      ∃ (V : Set M) (K'' : AbstractSimplicialComplex V) (H : Realization K'' → M) (gB : β ↪ V)
        (hgB : B.toPreAbstractSimplicialComplex.map gB ≤ K''.toPreAbstractSimplicialComplex),
        Finite V ∧ IsStarMImmersion I (min n ∞) H ∧ Injective H ∧
        range H = range G ∪ (extChartAt I x₀).symm '' P.space ∧
        H ∘ (SimplicialMap.ofMapLE gB hgB).realizationMap =
          f ∘ (SimplicialMap.ofMapLE fB hB).realizationMap ∧
        (∀ v, v ∈ range gB ↔
          H (vertex K'' v) ∈ range (f ∘ (SimplicialMap.ofMapLE fB hB).realizationMap)) ∧
        (∀ ρ ∈ K'', (ρ : Set V) ⊆ range gB → ρ ∈ B.toPreAbstractSimplicialComplex.map gB) ∧
        ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
          (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) →
          (∀ x, f x ∈ T ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ T) →
          ∀ x, H x ∈ T ↔ ∀ v ∈ x.val.support, H (vertex K'' v) ∈ T := by
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold I (min n ∞) M := IsManifold.of_le (min_le_left _ _)
  obtain ⟨J, hJ, hJf, g', hg', hsq', -, -, G, hG, hGi, hGB, hclose, hout, hlin, hconv, hhyp⟩ :=
    h.exists_isStarMImmersion_and_injective_and_eq_sum_of_disjoint hn hf hL hLs hLU hB hLB
      (Geometry.SimplicialComplex.isCompact_space_of_finite hP) hU (hPU.trans inter_subset_left)
      hUt hε
  have : Finite J.vertices := (Geometry.SimplicialComplex.finite_vertices hJf).to_subtype
  set e := hJ.coordinateRealizationHomeomorph hJf
  -- The vertices of `B` in `J` lie over those of `B` in `K`.
  have hb (b : β) : e (vertex _ (g' b)) = vertex K (fB b) := by
    simpa only [comp_apply, SimplicialMap.realizationMap_vertex, SimplicialMap.coe_ofMapLE] using
      congrFun hsq' (vertex B b)
  have hcovB := subset_compl_range_of_forall_face (fun y hy => (hPU hy).1) hout hLU hLB hb
  -- The part of `J` over the chart away from `B` contains every closed simplex meeting `φ⁻¹(|P|)`.
  obtain ⟨hle, hsrc, hmem⟩ := exists_map_restrict_chartComplex_le (I := I) (x₀ := x₀) G (range g')ᶜ
  have hcov (ρ : Face J.vertexScheme) (hρ : ∃ z, G (faceInclusion _ ρ z) ∈
      (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) :=
    hmem ρ.val (mem_map_chartComplex_of_forall_mem_source ρ fun w => (hlin ρ hρ w).1) (hcovB ρ hρ)
  have hdisj : Disjoint (range ((Function.Embedding.subtype _).trans
      (Function.Embedding.subtype _) : {v : chartVertices I G x₀ | v.val ∈ (range g')ᶜ} ↪ _))
      (range g') := Set.disjoint_left.mpr fun v ⟨a, ha⟩ hv => by
    rw [← ha] at hv
    exact a.property hv
  -- The two theorems relabel `B` with different, equal, decidability instances.
  have hg'' : B.toPreAbstractSimplicialComplex.map g' ≤
      J.vertexScheme.toPreAbstractSimplicialComplex := by convert hg'
  have hGB' : G ∘ (SimplicialMap.ofMapLE g' hg'').realizationMap =
      f ∘ (SimplicialMap.ofMapLE fB hB).realizationMap := by
    convert hGB
  obtain ⟨J', -, hJ'f, N, V, K'', fJ, fN, H, gB, hgB, hHB, hvB, hfaceB, hNf, -, -, -, -, hK'', hH,
      hHi, -, -, hHr, hHT⟩ :=
    hG.exists_isStarMImmersion_comp_eq_and_range_eq_union_of_disjoint hGi hle hsrc hP
      (fun y hy => hUt (hPU hy)) hcov (eq_sum_of_forall_face hlin hsrc) hg'' hdisj
  have hgB' : B.toPreAbstractSimplicialComplex.map gB ≤ K''.toPreAbstractSimplicialComplex := by
    convert hgB
  refine ⟨J, hJ, hJf, G, hG, hGi, hclose, hout, hconv, V, K'', H, gB, hgB',
    finite_of_forall_mem hJ'f hNf hK'', hH, hHi, hHr, by convert hHB.trans hGB',
    fun v => by rw [hvB, hGB'], fun ρ hρ hρB => by convert hfaceB ρ hρ hρB,
    fun T ℓ c hℓ hTℓ hfT => hHT T ℓ c hℓ hTℓ
      -- `G` meets `T` exactly where `f ∘ e` does, so exactly on its faces with all vertices in `T`.
      (iff_forall_mem_support_of_forall_iff
        (hJ.val_coordinateRealizationHomeomorph_eq_linearExtension hJf) hfT
        (hhyp T ℓ c hℓ hTℓ fun x _ => hfT x))⟩

/-- **One half-space chart step keeps the covered region and a subcomplex away from the chart.**
Let `M` be a Hausdorff `Cⁿ` manifold whose model has range the closed half-space
`{y | c ≤ ℓ y}` of a finite-dimensional real normed space, for a continuous linear functional `ℓ`;
for `ℓ = 0` and `c = 0` this is a manifold without boundary. Let `f` be an injective `Cⁿ` star
immersion, `1 ≤ n`, of a complex `K` on a finite vertex type into `M` which sends a point to the
boundary exactly when it sends every vertex of its carrier there, and `C` a compact set in the
interior of the image of `f`. Let `φ` be the extended chart at `x₀`, `P` a finite geometric complex
whose space lies in the model range, and `U` a bounded open neighbourhood of `|P|` whose closure,
within the model range, lies in the chart target. Let `L` and `B` be complexes relabelled into `K`
along injective vertex maps with disjoint ranges, such that `f` maps `|L|` into the chart source
and every closed simplex of `K` whose image meets `φ⁻¹(U)` is the image of a face of `L`.

Then there is an injective `C^(min n ∞)` star immersion `F` of a complex on finitely many points of
`M`, with the same property at the boundary, whose image has in its interior both `C` and the
interior in `M` of `φ⁻¹(|P|)`, which for a prescribed `δ > 0` adds to the image of `f` only points
of the chart source read within `δ` of `U`, and which leaves `B` unchanged: there is an injective
map `gB` from the vertices of `B` to those of the new complex, relabelling `B` into it, along which
`F` agrees with `f` on `|B|`, whose image consists of the vertices that `F` sends into `f(|B|)`, and
such that every face with all its vertices in the image of `gB` is the image of a face of `B`.

This is the step that the construction of a smooth triangulation of a non-compact manifold by
chart polyhedra iterates (Munkres, proof of Theorem 10.6). -/
theorem IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq_of_disjoint
    [Finite ι] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I n M]
    (h : IsStarMImmersion I n f) (hn : 1 ≤ n) (hf : Injective f)
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hI : range I = {y | c ≤ ℓ y})
    (hfbd : ∀ x, f x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ I.boundary M)
    {C : Set M} (hC : IsCompact C) (hCf : C ⊆ interior (range f))
    {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    {U : Set E} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPU : P.space ⊆ U ∩ range I)
    (hUt : closure U ∩ range I ⊆ (extChartAt I x₀).target)
    {α : Type*} {L : AbstractSimplicialComplex α} {fL : α ↪ ι}
    (hL : L.toPreAbstractSimplicialComplex.map fL ≤ K.toPreAbstractSimplicialComplex)
    (hLs : ∀ y, f ((SimplicialMap.ofMapLE fL hL).realizationMap y) ∈ (extChartAt I x₀).source)
    (hLU : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map fL)
    {β : Type*} {B : AbstractSimplicialComplex β} {fB : β ↪ ι}
    (hB : B.toPreAbstractSimplicialComplex.map fB ≤ K.toPreAbstractSimplicialComplex)
    (hLB : Disjoint (range fL) (range fB)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : Set M) (K' : AbstractSimplicialComplex V) (F : Realization K' → M) (gB : β ↪ V)
      (hgB : B.toPreAbstractSimplicialComplex.map gB ≤ K'.toPreAbstractSimplicialComplex),
      Finite V ∧ IsStarMImmersion I (min n ∞) F ∧ Injective F ∧
        (∀ x, F x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, F (vertex K' v) ∈ I.boundary M) ∧
        C ∪ interior ((extChartAt I x₀).symm '' P.space) ⊆ interior (range F) ∧
        range F ⊆
          range f ∪ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Metric.thickening δ U ∧
        F ∘ (SimplicialMap.ofMapLE gB hgB).realizationMap =
          f ∘ (SimplicialMap.ofMapLE fB hB).realizationMap ∧
        (∀ v, v ∈ range gB ↔
          F (vertex K' v) ∈ range (f ∘ (SimplicialMap.ofMapLE fB hB).realizationMap)) ∧
        ∀ ρ ∈ K', (ρ : Set V) ⊆ range gB → ρ ∈ B.toPreAbstractSimplicialComplex.map gB := by
  -- Only the part of the perturbation support within the model range matters.
  obtain ⟨ε, hε, hcover⟩ := exists_pos_forall_subset_interior_range_of_range_eq hI x₀
    (h.continuous.isClosedEmbedding hf).isInducing hC hCf
    (hUb.isCompact_closure.inter_right I.isClosed_range) hUt
  obtain ⟨J, hJ, hJf, G, hG, -, hclose, hout, hconv, V, K', F, gB, hgB, hV, hF, hFi, hFr, hFB,
      hvB, hfaceB, hFT⟩ :=
    h.exists_isStarMImmersion_range_eq_union_of_disjoint hn hf hL hLs hLU hB hLB hP hU hPU
      ((inter_subset_inter_left _ subset_closure).trans hUt) (lt_min hε hδ)
  set e := hJ.coordinateRealizationHomeomorph hJf
  -- The new image leaves the old one only within `δ` of `U` in the chart.
  have hFU : range F ⊆
      range f ∪ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Metric.thickening δ U := by
    rw [hFr]
    rintro _ (⟨x, rfl⟩ | ⟨y, hy, rfl⟩)
    · by_cases hx : f (e x) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U
      · obtain ⟨hxs, hxε⟩ := hclose x hx.1
        exact Or.inr ⟨hxs, Metric.mem_thickening_iff.mpr
          ⟨_, hx.2, (dist_eq_norm _ _).trans_lt (hxε.trans_le (min_le_right _ _))⟩⟩
      · exact Or.inl (hout x hx ▸ mem_range_self _)
    · have hyt := hUt ⟨subset_closure (hPU hy).1, (hPU hy).2⟩
      refine Or.inr ⟨(extChartAt I x₀).map_target hyt, ?_⟩
      rw [mem_preimage, (extChartAt I x₀).right_inv hyt]
      exact Metric.self_subset_thickening hδ _ (hPU hy).1
  exact ⟨V, K', F, gB, hgB, hV, hF, hFi, iff_forall_mem_boundary_of_range_eq hI hFT hfbd,
    union_subset_interior_range_of_range_eq hI hcover e.symm.continuous e.apply_symm_apply
      hG.continuous (fun x hx => (hclose x hx).imp_right (·.trans_le (min_le_left _ _))) hout hconv
      (fun x x' _ hx hxx' => (hfbd x').mpr fun v hv => (hfbd x).mp hx v (hxx' hv)) hFr,
    hFU, hFB, hvB, hfaceB⟩

end Disjoint

end TauCeti
