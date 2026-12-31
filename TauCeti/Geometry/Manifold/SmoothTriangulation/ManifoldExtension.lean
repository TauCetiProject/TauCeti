/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Extension
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.HalfSpace

/-!
# Extending an embedded complex over a polyhedron in a chart of a manifold

Let `G : |K| → M` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex on a finite vertex
type into a manifold modelled on a finite-dimensional real normed space, and let `φ` be the
extended chart at a point `x₀`. Let `P` be a finite geometric complex in the chart target, for
instance a simplex of the chart still to be triangulated. Suppose that the part of `K` over the
chart is given as a complex `L` relabelled into `K`, whose realization `G` maps into the chart
source, such that

* every closed simplex of `K` whose image meets `φ⁻¹(|P|)` comes from `L`, and
* `G` read in the chart is linear in barycentric coordinates on every closed simplex of `L` whose
  image meets `φ⁻¹(|P|)`.

Then the embedded complex and `φ⁻¹(|P|)` together are again one embedded complex: there are a
finite subdivision `J` of the coordinate complex of `K`, a finite geometric complex `N` in the
chart target containing a subdivision of `P`, and an injective `Cⁿ` star immersion `H` of a
complex `K''` whose faces are those of `J` and of `N`, restricting to `G` read on `J` and to `φ⁻¹`
on `|N|`, with image `G(|K|) ∪ φ⁻¹(|P|)`. The vertices of `K''` are labelled by their images in
`M`.

The hypotheses are what the rectification of an embedded complex in a chart provides
(`TauCeti.IsStarMImmersion.eventually_exists_isStarMImmersion_and_injective_and_eq_sum`), with `L`
the part of the complex lying over the chart source. This is the step of Whitehead's and Munkres'
construction of a smooth triangulation of a manifold which enlarges the triangulated part of the
manifold inside one coordinate chart; the complex need not lie in one chart.

## Construction

Read in the chart, `G` restricts on `|L|` to a Euclidean injective star immersion `g`. The
Euclidean extension `TauCeti.IsStarImmersion.exists_isStarImmersion_comp_eq_and_range_eq_union`
gives a finite subdivision `JL` of the coordinate complex of `L` and an embedded complex `KL`
in `E` with faces those of `JL` and of `N`, with image `g(|L|) ∪ |P|`. The relative subdivision
`Geometry.SimplicialComplex.IsSubdivision.exists_comp_realizationMap_ofMapLE_eq` extends `JL` to a
finite subdivision `J` of the coordinate complex of `K`, whose part over `|L|` is a copy of `JL`.
Labelling every vertex by its image in `M`, the faces of `J` and of `KL` form one complex `K''`,
and `G` read on `J` and `φ⁻¹` read on `KL` glue to `H` along the copy of `JL` in both
(`TauCeti.exists_isStarMImmersion_injective_range_eq_union`). The two maps meet only there: a
point of `|J|` sent into `φ⁻¹(g(|L|) ∪ |P|)` lies over `|L|`. The closed stars are compatible: a
point of a face of `N` not coming from `JL` lies in `φ⁻¹(|P|)`, so every closed simplex of `J`
through it lies over `|L|`.

## Keeping a subcomplex away from the chart

In the construction of a smooth triangulation of a non-compact manifold (Munkres, proof of
Theorem 10.6), infinitely many chart steps are made, and the embedded complexes must stabilize
near every point, so a step may change the complex only near its chart. Let `B` be relabelled
into `K` with no vertex in common with `L`, for instance the full subcomplex on the vertices away
from the chart. Extending `JL` to `J` by the relative subdivision theorem for disjoint
subcomplexes
(`IsSubdivision.exists_comp_realizationMap_ofMapLE_eq_and_comp_eq_of_disjoint`)
keeps `B` unchanged in `J`. No vertex of `N` is a vertex of `B`: the vertices of `N` lie over
`G(|L|) ∪ φ⁻¹(|P|)`, which `G(|B|)` does not meet. So the faces of `K''` with vertices over `B`
come from `J`, hence from `B`, and `B` survives the gluing as literally the same simplices with
the same map.

## Main results

* `TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_eq_and_range_eq_union`: an injective star
  immersion into a manifold whose part over a chart is linear near a finite polyhedron `P` of the
  chart extends, after a subdivision, to an injective star immersion of one complex with image its
  own image union `φ⁻¹(|P|)`. If the immersion meets a supporting hyperplane of the chart target,
  such as the boundary in a boundary chart, in a full subcomplex, so does the extension.
* `TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_eq_and_range_eq_union_of_disjoint`: the
  same extension can be chosen to keep, unchanged and with the same map, a relabelled subcomplex
  with no vertex in common with the part of the complex over the chart.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together triangulations, Theorems 10.5–10.6, Theorem 10.6 for the
  non-compact case).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

noncomputable section

open Set Function AbstractSimplicialComplex TauCeti.SetLike
open _root_.PreAbstractSimplicialComplex (SimplicialMap mem_map_iff)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (mem_range_realizationMap_ofMapLE_iff
  mem_range_realizationMap_ofMapLE_of_forall_face realizationMap_ofMapLE_injective
  support_realizationMap iff_forall_mem_support_of_support_mem_map
  disjoint_range_realizationMap_ofMapLE)
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] Classical.decEq

variable {ι α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex α} {f : α ↪ ι}

namespace ManifoldExtension

/-- A point of `|K|` which `G` sends into `φ⁻¹(φ(G(|L|)) ∪ |P|)` lies over `|L|`, when every
closed simplex of `K` whose image meets `φ⁻¹(|P|)` comes from `L`. -/
private theorem mem_range_of_mem_union {G : Realization K → M} (hGi : Injective G) {x₀ : M}
    {hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex}
    (hsrc : ∀ y, G ((SimplicialMap.ofMapLE f hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {P : Geometry.SimplicialComplex ℝ E}
    (hcov : ∀ σ : Face K, (∃ z, G (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map f)
    {q : Realization K} (hq : G q ∈ (extChartAt I x₀).source)
    (hqP : extChartAt I x₀ (G q) ∈
      range (extChartAt I x₀ ∘ G ∘ (SimplicialMap.ofMapLE f hL).realizationMap) ∪ P.space) :
    q ∈ range (SimplicialMap.ofMapLE f hL).realizationMap := by
  rcases hqP with ⟨y, hy⟩ | hqP
  · exact ⟨y, hGi ((extChartAt I x₀).injOn (hsrc y) hq hy)⟩
  · exact mem_range_realizationMap_ofMapLE_of_forall_face hL
      (P := fun q => G q ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) hcov ⟨hq, hqP⟩

/-- In the Euclidean extension, a point of a closed simplex of the extended complex `KL` that does
not come from the subdivision `JL` is sent into `|P|`. -/
private theorem apply_mem_space {JL : Geometry.SimplicialComplex ℝ (α → ℝ)}
    {N P : Geometry.SimplicialComplex ℝ E} {V : Set E} {KL : AbstractSimplicialComplex V}
    {fM : SimplicialMap JL.vertexScheme.toPreAbstractSimplicialComplex
      KL.toPreAbstractSimplicialComplex}
    {fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
      KL.toPreAbstractSimplicialComplex}
    {HL : Realization KL → E} {p : JL.vertices → E}
    (hNP : ∀ τ ∈ N.faces, (∃ ρ ∈ JL.vertexScheme, ρ.image p = τ) ∨
      convexHull ℝ (τ : Set E) ⊆ P.space)
    (hfM : ∀ v, (fM v : E) = p v) (hfN : ∀ w, (fN w : E) = w)
    (hKL : ∀ σ ∈ KL, σ ∈ JL.vertexScheme.toPreAbstractSimplicialComplex.map fM ∨
      σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN)
    (hHLN : HL ∘ fN.realizationMap = N.realizationToAmbient) {τ : Finset V} (hτ : τ ∈ KL)
    (hτM : τ ∉ JL.vertexScheme.toPreAbstractSimplicialComplex.map fM) {z : Realization KL}
    (hz : z.val.support ⊆ τ) : HL z ∈ P.space := by
  obtain ⟨τN, hτN, rfl⟩ := (hKL τ hτ).resolve_left hτM
  -- The face `τN` of `N` does not come from `JL`, so its closed simplex lies in `|P|`.
  have hτP : convexHull ℝ ((τN.map (Embedding.subtype (· ∈ N.vertices)) : Finset E) : Set E) ⊆
      P.space := by
    refine (hNP _ (Geometry.SimplicialComplex.mem_vertexScheme_iff.mp hτN)).resolve_left ?_
    rintro ⟨ρ, hρ, hρτ⟩
    refine hτM ⟨ρ, hρ, Finset.image_injective Subtype.val_injective ?_⟩
    rw [Finset.image_image, Finset.image_image, show Subtype.val ∘ fM = p from funext hfM,
      show (Subtype.val ∘ fN : N.vertices → E) = Subtype.val from funext hfN, hρτ,
      Finset.map_eq_image, Embedding.coe_subtype]
  have hfNi : Injective fN := fun w w' hww' =>
    Subtype.ext ((hfN w).symm.trans ((congrArg Subtype.val hww').trans (hfN w')))
  -- `z` is the image of a point `z'` of the closed simplex of `τN`.
  have hzN : z.val.support ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN :=
    ((N.vertexScheme.toPreAbstractSimplicialComplex.map fN).isRelLowerSet_faces
      ⟨τN, hτN, rfl⟩).2 hz (support_nonempty _ z)
  obtain ⟨z', rfl⟩ : z ∈ range fN.realizationMap := by
    rw [← show SimplicialMap.ofMapLE (⇑fN) fN.map_le = fN from
      DFunLike.coe_injective (SimplicialMap.coe_ofMapLE _ _)]
    exact (mem_range_realizationMap_ofMapLE_iff fN.map_le).mpr hzN
  rw [support_realizationMap, Finset.image_subset_image_iff hfNi] at hz
  rw [← comp_apply (f := HL), hHLN]
  exact hτP ((Geometry.SimplicialComplex.realizationToAmbient_mem_convexHull_map_iff
    ⟨τN, hτN⟩ z').mpr hz)

/-- A face of the subdivision `J` of `K` whose closed simplex contains a point sent to `φ⁻¹(p)`,
for a point `p` of `|P|`, comes from the copy of `JL` in `J`: the closed simplex of `K` carrying
it meets `φ⁻¹(|P|)`, so it lies over `|L|`. -/
private theorem mem_map_of_mem_preimage {G : Realization K → M} {x₀ : M}
    {hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex}
    {P : Geometry.SimplicialComplex ℝ E}
    (hcov : ∀ σ : Face K, (∃ z, G (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map f)
    {JL : Geometry.SimplicialComplex ℝ (α → ℝ)} {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJf : J.faces.Finite) {g : JL.vertices ↪ J.vertices}
    (hrange : ∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
      range (SimplicialMap.ofMapLE f hL).realizationMap)
    (hface : ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
      ρ ∈ JL.vertexScheme.toPreAbstractSimplicialComplex.map g)
    (hPt : P.space ⊆ (extChartAt I x₀).target)
    {ρ : Finset J.vertices} (hρ : ρ ∈ J.vertexScheme) {x : Realization J.vertexScheme}
    (hxρ : x.val.support ⊆ ρ) {p : E} (hp : p ∈ P.space)
    (hxp : G (hJ.coordinateRealizationHomeomorph hJf x) = (extChartAt I x₀).symm p) :
    ρ ∈ JL.vertexScheme.toPreAbstractSimplicialComplex.map g := by
  set eJ := hJ.coordinateRealizationHomeomorph hJf
  have hx : G (eJ x) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space := by
    rw [hxp, mem_inter_iff, mem_preimage, (extChartAt I x₀).right_inv (hPt hp)]
    exact ⟨(extChartAt I x₀).map_target (hPt hp), hp⟩
  obtain ⟨w, rfl⟩ := (mem_range_faceInclusion_iff _ ⟨ρ, hρ⟩ x).mpr hxρ
  exact hJ.mem_map_of_forall_face hJf hrange hface
    (P := fun y => G y ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) hcov ⟨ρ, hρ⟩
    ⟨w, hx⟩

/-- A point of the subdivision `J` of `K` which `G` sends to a point of `φ⁻¹(HL(|KL|))` lies in
the copy of `JL` in `J`, when `HL(|KL|) = φ(G(|L|)) ∪ |P|`. -/
private theorem mem_range_of_apply_eq {G : Realization K → M} (hGi : Injective G) {x₀ : M}
    {hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex}
    (hsrc : ∀ y, G ((SimplicialMap.ofMapLE f hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {P : Geometry.SimplicialComplex ℝ E} (hPt : P.space ⊆ (extChartAt I x₀).target)
    (hcov : ∀ σ : Face K, (∃ z, G (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map f)
    {JL : Geometry.SimplicialComplex ℝ (α → ℝ)} {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    {hJL : JL.IsSubdivision (L.imageComplex _ (injective_linearExtension_single L))}
    {hJLf : JL.faces.Finite}
    {hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K))}
    {hJf : J.faces.Finite} {g : JL.vertices ↪ J.vertices}
    {hg : JL.vertexScheme.toPreAbstractSimplicialComplex.map g ≤
      J.vertexScheme.toPreAbstractSimplicialComplex}
    (hsq : hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
      (SimplicialMap.ofMapLE f hL).realizationMap ∘ hJL.coordinateRealizationHomeomorph hJLf)
    {V : Set E} {KL : AbstractSimplicialComplex V} {HL : Realization KL → E}
    (hHLr : range HL =
      range (extChartAt I x₀ ∘ G ∘ (SimplicialMap.ofMapLE f hL).realizationMap) ∪ P.space)
    {x : Realization J.vertexScheme} {z : Realization KL}
    (hxz : G (hJ.coordinateRealizationHomeomorph hJf x) = (extChartAt I x₀).symm (HL z)) :
    x ∈ range (SimplicialMap.ofMapLE g hg).realizationMap := by
  have hzt : HL z ∈ (extChartAt I x₀).target := by
    rcases (hHLr ▸ mem_range_self z : HL z ∈ _ ∪ P.space) with ⟨y, hy⟩ | hzP
    · exact hy ▸ (extChartAt I x₀).map_source (hsrc y)
    · exact hPt hzP
  obtain ⟨y, hy⟩ := mem_range_of_mem_union hGi hsrc hcov
    (hxz ▸ (extChartAt I x₀).map_target hzt) (by
      rw [hxz, (extChartAt I x₀).right_inv hzt, ← hHLr]
      exact mem_range_self z)
  obtain ⟨y', rfl⟩ := (hJL.coordinateRealizationHomeomorph hJLf).surjective y
  exact ⟨y', (hJ.coordinateRealizationHomeomorph hJf).injective ((congrFun hsq y').trans hy)⟩

/-- A face of the glued complex comes from `J` or from `N`: a face coming from the extended
complex `KL` comes from `JL`, hence from `J`, or from `N`. -/
private theorem mem_map_or_mem_map_comp {δ γ β ν κ : Type*} [DecidableEq δ] [DecidableEq β]
    [DecidableEq κ] {A : PreAbstractSimplicialComplex δ} {C : PreAbstractSimplicialComplex γ}
    {B : PreAbstractSimplicialComplex β} {D : PreAbstractSimplicialComplex ν}
    {K'' : PreAbstractSimplicialComplex κ} {fJ : SimplicialMap A K''} {fB : SimplicialMap B K''}
    {fM : SimplicialMap C B} {fN : SimplicialMap D B} {g : γ → δ} (hg : C.map g ≤ A)
    (hK'' : ∀ σ ∈ K'', σ ∈ A.map fJ ∨ σ ∈ B.map fB) (hB : ∀ τ ∈ B, τ ∈ C.map fM ∨ τ ∈ D.map fN)
    (hlab : fJ ∘ g = fB ∘ fM) {σ : Finset κ} (hσ : σ ∈ K'') :
    σ ∈ A.map fJ ∨ σ ∈ D.map (fB.comp fN) := by
  rcases hK'' σ hσ with hσA | ⟨τ, hτ, rfl⟩
  · exact Or.inl hσA
  rcases hB τ hτ with ⟨ρ, hρ, rfl⟩ | ⟨τN, hτN, rfl⟩
  · refine Or.inl ⟨ρ.image g, hg ⟨ρ, hρ, rfl⟩, ?_⟩
    dsimp only
    rw [Finset.image_image, Finset.image_image, hlab]
  · exact Or.inr ⟨τN, hτN, by dsimp only; rw [Finset.image_image, SimplicialMap.coe_comp]⟩

/-- Read through the inverse chart, a finite geometric complex in the chart target meets a set
`T`, which the chart reads as the hyperplane `ℓ = c` bounding a half-space containing the chart
target, exactly on its faces whose vertices all lie in `T`. -/
private theorem extChartAt_symm_realizationToAmbient_mem_iff {x₀ : M}
    {N : Geometry.SimplicialComplex ℝ E} (hN : N.space ⊆ (extChartAt I x₀).target) {T : Set M}
    {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} (hℓ : ∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w)
    (hTℓ : ∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c)
    (y : Realization N.vertexScheme) :
    (extChartAt I x₀).symm (N.realizationToAmbient y) ∈ T ↔
      ∀ u ∈ y.val.support, (extChartAt I x₀).symm (N.realizationToAmbient (vertex _ u)) ∈ T := by
  have hT (w) (hw : w ∈ (extChartAt I x₀).target) : (extChartAt I x₀).symm w ∈ T ↔ ℓ w = c := by
    rw [hTℓ _ ((extChartAt I x₀).map_target hw), (extChartAt I x₀).right_inv hw]
  have hv (u : N.vertices) : (u : E) ∈ (extChartAt I x₀).target := hN <| by
    simpa using N.realizationToAmbient_mem_space (vertex _ u)
  rw [hT _ (hN (N.realizationToAmbient_mem_space y)),
    Geometry.SimplicialComplex.realizationToAmbient_apply, ← linearExtension_apply,
    ℓ.apply_linearExtension_eq_iff_of_le _ y fun u _ => hℓ _ (hv u)]
  simp only [Geometry.SimplicialComplex.realizationToAmbient_vertex]
  exact forall₂_congr fun u _ => (hT _ (hv u)).symm

/-- **The glued map meets a hyperplane in a full subcomplex.** Let `H : |K''| → M` restrict to `G`
read on a subdivision `J` of `K` and to the inverse chart on a complex `N` in the chart target, with
every face of `K''` coming from `J` or from `N`. If `G` meets a set `T`, which the chart reads as
the hyperplane `ℓ = c` bounding a half-space containing the chart target, exactly on its faces
whose vertices all lie in `T`, then so does `H`. -/
private theorem iff_forall_mem_support_of_comp_eq {G : Realization K → M} {x₀ : M}
    {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJf : J.faces.Finite) {N : Geometry.SimplicialComplex ℝ E}
    (hNt : N.space ⊆ (extChartAt I x₀).target) {V : Set M} {K'' : AbstractSimplicialComplex V}
    {fJ : SimplicialMap J.vertexScheme.toPreAbstractSimplicialComplex
      K''.toPreAbstractSimplicialComplex}
    {fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
      K''.toPreAbstractSimplicialComplex}
    {H : Realization K'' → M}
    (hK'' : ∀ σ ∈ K'', σ ∈ J.vertexScheme.toPreAbstractSimplicialComplex.map fJ ∨
      σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN)
    (hHJ : H ∘ fJ.realizationMap = G ∘ hJ.coordinateRealizationHomeomorph hJf)
    (hHN : H ∘ fN.realizationMap = (extChartAt I x₀).symm ∘ N.realizationToAmbient)
    {T : Set M} {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} (hℓ : ∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w)
    (hTℓ : ∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c)
    (hGT : ∀ x, G x ∈ T ↔ ∀ v ∈ x.val.support, G (vertex K v) ∈ T) (x : Realization K'') :
    H x ∈ T ↔ ∀ v ∈ x.val.support, H (vertex K'' v) ∈ T := by
  rcases hK'' _ (support_mem _ x) with hx | hx
  · refine iff_forall_mem_support_of_support_mem_map fJ (P := (H · ∈ T)) (fun y => ?_) hx
    have hJ' (z) : H (fJ.realizationMap z) = G (hJ.coordinateRealizationHomeomorph hJf z) :=
      congrFun hHJ z
    simp only [hJ']
    exact iff_forall_mem_support_of_val_eq_linearExtension (P := (G · ∈ T)) hGT
      (hJ.val_coordinateRealizationHomeomorph_eq_linearExtension hJf) y
  · refine iff_forall_mem_support_of_support_mem_map fN (P := (H · ∈ T)) (fun y => ?_) hx
    have hN' (z) : H (fN.realizationMap z) = (extChartAt I x₀).symm (N.realizationToAmbient z) :=
      congrFun hHN z
    simp only [hN']
    exact extChartAt_symm_realizationToAmbient_mem_iff hNt hℓ hTℓ y


/-- No point of `|B|`, for `B` relabelled into `K` with no vertex in common with `L`, is sent by
`G` to `φ⁻¹(w)` for a point `w` of the chart target in `φ(G(|L|)) ∪ |P|`, when every closed simplex
of `K` whose image meets `φ⁻¹(|P|)` comes from `L`. -/
private theorem apply_ne_extChartAt_symm_of_disjoint {G : Realization K → M} (hGi : Injective G)
    {x₀ : M} {hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex}
    (hsrc : ∀ y, G ((SimplicialMap.ofMapLE f hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {P : Geometry.SimplicialComplex ℝ E}
    (hcov : ∀ σ : Face K, (∃ z, G (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map f)
    {β : Type*} {B : AbstractSimplicialComplex β} {fB : β → ι}
    (hB : B.toPreAbstractSimplicialComplex.map fB ≤ K.toPreAbstractSimplicialComplex)
    (hLB : Disjoint (range f) (range fB)) (y : Realization B) {w : E}
    (hwt : w ∈ (extChartAt I x₀).target)
    (hw : w ∈ range (extChartAt I x₀ ∘ G ∘ (SimplicialMap.ofMapLE f hL).realizationMap) ∪
      P.space) :
    G ((SimplicialMap.ofMapLE fB hB).realizationMap y) ≠ (extChartAt I x₀).symm w := by
  intro hyw
  have hq := (extChartAt I x₀).map_target hwt
  rw [← hyw] at hq
  have hj := mem_range_of_mem_union hGi hsrc hcov hq
    (by rwa [hyw, (extChartAt I x₀).right_inv hwt])
  exact Set.disjoint_left.mp (disjoint_range_realizationMap_ofMapLE hL hB hLB) hj ⟨y, rfl⟩

/-- A complex `B` relabelled into `K` with no vertex in common with `L`, and kept by the subdivision
`J` as a copy along `g'`, relabels into the glued complex `K''` along `fJ ∘ g'`: `H` agrees with
`G` on it, and its vertices and faces are those of `K''` over `G(|B|)`. -/
private theorem exists_comp_realizationMap_ofMapLE_eq_of_disjoint {G : Realization K → M}
    (hGi : Injective G) {x₀ : M}
    {hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex}
    (hsrc : ∀ y, G ((SimplicialMap.ofMapLE f hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {P : Geometry.SimplicialComplex ℝ E}
    (hcov : ∀ σ : Face K, (∃ z, G (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map f)
    {β : Type*} {B : AbstractSimplicialComplex β} {fB : β → ι}
    (hB : B.toPreAbstractSimplicialComplex.map fB ≤ K.toPreAbstractSimplicialComplex)
    (hLB : Disjoint (range f) (range fB)) {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    {hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K))}
    {hJf : J.faces.Finite} {g' : β ↪ J.vertices}
    {hg' : B.toPreAbstractSimplicialComplex.map g' ≤ J.vertexScheme.toPreAbstractSimplicialComplex}
    (hsqB : hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g' hg').realizationMap =
      (SimplicialMap.ofMapLE fB hB).realizationMap)
    (hfaceB : ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g' →
      ρ ∈ B.toPreAbstractSimplicialComplex.map g')
    {N : Geometry.SimplicialComplex ℝ E} (hNt : N.space ⊆ (extChartAt I x₀).target)
    (hNsp : N.space ⊆
      range (extChartAt I x₀ ∘ G ∘ (SimplicialMap.ofMapLE f hL).realizationMap) ∪ P.space)
    {V : Set M} {K'' : AbstractSimplicialComplex V}
    {fJ : SimplicialMap J.vertexScheme.toPreAbstractSimplicialComplex
      K''.toPreAbstractSimplicialComplex}
    {fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
      K''.toPreAbstractSimplicialComplex}
    {H : Realization K'' → M}
    (hfJ : ∀ v, (fJ v : M) = G (hJ.coordinateRealizationHomeomorph hJf (vertex _ v)))
    (hfN : ∀ w, (fN w : M) = (extChartAt I x₀).symm w)
    (hK'' : ∀ σ ∈ K'', σ ∈ J.vertexScheme.toPreAbstractSimplicialComplex.map fJ ∨
      σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN)
    (hHi : Injective H) (hHJ : H ∘ fJ.realizationMap = G ∘ hJ.coordinateRealizationHomeomorph hJf) :
    ∃ (gB : β ↪ V)
      (hgB : B.toPreAbstractSimplicialComplex.map gB ≤ K''.toPreAbstractSimplicialComplex),
      H ∘ (SimplicialMap.ofMapLE gB hgB).realizationMap =
          G ∘ (SimplicialMap.ofMapLE fB hB).realizationMap ∧
      (∀ v, v ∈ range gB ↔
          H (vertex K'' v) ∈ range (G ∘ (SimplicialMap.ofMapLE fB hB).realizationMap)) ∧
      ∀ ρ ∈ K'', (ρ : Set V) ⊆ range gB → ρ ∈ B.toPreAbstractSimplicialComplex.map gB := by
  -- The vertices of `K''` are labelled by their images under `H`, so `fJ` is injective, and `B`
  -- relabels into `K''` along `fJ ∘ g'`.
  have hfJi : Injective fJ := fun u u' huu' => vertex_injective _
    ((hJ.coordinateRealizationHomeomorph hJf).injective (hGi
      ((hfJ u).symm.trans ((congrArg Subtype.val huu').trans (hfJ u')))))
  set gB : β ↪ V := g'.trans ⟨fJ, hfJi⟩
  have hgBc : ⇑gB = fJ ∘ g' := by rw [Embedding.coe_trans, Embedding.coeFn_mk]
  set ψ := fJ.comp (SimplicialMap.ofMapLE g' hg')
  have hψ : ⇑ψ = ⇑gB := by rw [SimplicialMap.coe_comp, SimplicialMap.coe_ofMapLE, hgBc]
  have hgB : B.toPreAbstractSimplicialComplex.map gB ≤ K''.toPreAbstractSimplicialComplex := by
    rw [← hψ]
    exact ψ.map_le
  have hsq : H ∘ (SimplicialMap.ofMapLE gB hgB).realizationMap =
      G ∘ (SimplicialMap.ofMapLE fB hB).realizationMap := by
    rw [show SimplicialMap.ofMapLE gB hgB = ψ from
      DFunLike.coe_injective (by rw [SimplicialMap.coe_ofMapLE, hψ]),
      SimplicialMap.realizationMap_comp, ContinuousMap.coe_comp, ← comp_assoc, hHJ, comp_assoc,
      hsqB]
  refine ⟨gB, hgB, hsq, fun v => ⟨?_, ?_⟩, fun ρ hρ hρB => ?_⟩
  · rintro ⟨b, rfl⟩
    refine ⟨vertex B b, ?_⟩
    rw [← hsq, comp_apply, SimplicialMap.realizationMap_vertex, SimplicialMap.coe_ofMapLE]
  · -- A vertex sent into `G(|B|)` is, by injectivity of `H`, the image of a point of `|B|`.
    rintro ⟨y, hy⟩
    rw [← hsq, comp_apply] at hy
    have hv := (mem_range_realizationMap_ofMapLE_iff hgB).mp ⟨y, hHi hy⟩
    rw [support_vertex] at hv
    obtain ⟨σ, -, hσ⟩ := hv
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp (hσ ▸ Finset.mem_singleton_self v)
    exact ⟨b, hb⟩
  rcases hK'' ρ hρ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · -- A face coming from `J` with all its vertices over `B` comes from `B`.
    have hτg : (τ : Set J.vertices) ⊆ range g' := fun u hu => by
      obtain ⟨b, hb⟩ := hρB (Finset.mem_coe.mpr (Finset.mem_image_of_mem fJ hu))
      exact ⟨b, hfJi (by rw [← hb, hgBc, comp_apply])⟩
    obtain ⟨σ, hσ, rfl⟩ := hfaceB τ hτ hτg
    exact ⟨σ, hσ, by dsimp only; rw [Finset.image_image, hgBc]⟩
  · -- No vertex of `N` is a vertex of `B`: it lies over `φ(G(|L|)) ∪ |P|`.
    obtain ⟨w, hw⟩ := (N.vertexScheme.isRelLowerSet_faces hτ).1
    obtain ⟨b, hb⟩ := hρB (Finset.mem_coe.mpr (Finset.mem_image_of_mem fN hw))
    have hwN := N.vertices_subset_space w.property
    refine (apply_ne_extChartAt_symm_of_disjoint hGi hsrc hcov hB hLB (vertex B b) (hNt hwN)
      (hNsp hwN) ?_).elim
    rw [← hfN, ← hb, hgBc, comp_apply, hfJ, ← congrFun hsqB (vertex B b), comp_apply,
      SimplicialMap.realizationMap_vertex, SimplicialMap.coe_ofMapLE]

/-- The extension of an embedded complex over a polyhedron in a chart, for any way `hext` of
extending a subdivision of the part `L` over the chart to a subdivision of `K` with a property `Q`.
It also records that the triangulated part `N` of the chart lies over `φ(G(|L|)) ∪ |P|`. -/
private theorem exists_isStarMImmersion_of_forall_exists_isSubdivision [Finite ι]
    [FiniteDimensional ℝ E] [IsManifold I n M] [IsManifold I 1 M] {G : Realization K → M}
    (hG : IsStarMImmersion I n G) (hGi : Injective G) {x₀ : M}
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    (hsrc : ∀ y, G ((SimplicialMap.ofMapLE f hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    (hPt : P.space ⊆ (extChartAt I x₀).target)
    (hcov : ∀ σ : Face K, (∃ z, G (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map f)
    (hlin : ∀ σ : Face L,
      (∃ z, extChartAt I x₀ (G ((SimplicialMap.ofMapLE f hL).realizationMap
        (faceInclusion L σ z))) ∈ P.space) →
      ∀ z : StandardSimplex σ.val,
        extChartAt I x₀ (G ((SimplicialMap.ofMapLE f hL).realizationMap (faceInclusion L σ z))) =
          ∑ a : σ.val, z.val a •
            extChartAt I x₀ (G ((SimplicialMap.ofMapLE f hL).realizationMap (vertex L a))))
    (Q : ∀ J : Geometry.SimplicialComplex ℝ (ι → ℝ),
      J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)) → J.faces.Finite →
        Prop)
    (hext : ∀ (JL : Geometry.SimplicialComplex ℝ (α → ℝ))
      (hJL : JL.IsSubdivision (L.imageComplex _ (injective_linearExtension_single L)))
      (hJLf : JL.faces.Finite),
      ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
        (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
        (hJf : J.faces.Finite) (g : JL.vertices ↪ J.vertices)
        (hg : JL.vertexScheme.toPreAbstractSimplicialComplex.map g ≤
          J.vertexScheme.toPreAbstractSimplicialComplex),
        hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
            (SimplicialMap.ofMapLE f hL).realizationMap ∘ hJL.coordinateRealizationHomeomorph hJLf ∧
        (∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
            range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
        (∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
          ρ ∈ JL.vertexScheme.toPreAbstractSimplicialComplex.map g) ∧
        Q J hJ hJf) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (N : Geometry.SimplicialComplex ℝ E) (V : Set M)
      (K'' : AbstractSimplicialComplex V)
      (fJ : SimplicialMap J.vertexScheme.toPreAbstractSimplicialComplex
        K''.toPreAbstractSimplicialComplex)
      (fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
        K''.toPreAbstractSimplicialComplex)
      (H : Realization K'' → M),
      Q J hJ hJf ∧
      N.space ⊆ range (extChartAt I x₀ ∘ G ∘ (SimplicialMap.ofMapLE f hL).realizationMap) ∪
        P.space ∧
      N.faces.Finite ∧
      (∃ P' : Geometry.SimplicialComplex ℝ E, P'.IsSubdivision P ∧ P'.faces ⊆ N.faces) ∧
      N.space ⊆ (extChartAt I x₀).target ∧
      (∀ v, (fJ v : M) = G (hJ.coordinateRealizationHomeomorph hJf (vertex _ v))) ∧
      (∀ w, (fN w : M) = (extChartAt I x₀).symm w) ∧
      (∀ σ ∈ K'', σ ∈ J.vertexScheme.toPreAbstractSimplicialComplex.map fJ ∨
        σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN) ∧
      IsStarMImmersion I n H ∧ Injective H ∧
      H ∘ fJ.realizationMap = G ∘ hJ.coordinateRealizationHomeomorph hJf ∧
      H ∘ fN.realizationMap = (extChartAt I x₀).symm ∘ N.realizationToAmbient ∧
      range H = range G ∪ (extChartAt I x₀).symm '' P.space ∧
      ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
        (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) →
        (∀ x, G x ∈ T ↔ ∀ v ∈ x.val.support, G (vertex K v) ∈ T) →
        ∀ x, H x ∈ T ↔ ∀ v ∈ x.val.support, H (vertex K'' v) ∈ T := by
  have : Finite α := Finite.of_injective f f.injective
  set φ := extChartAt I x₀
  set j := (SimplicialMap.ofMapLE f hL).realizationMap
  -- Read in the chart, `G` restricts on `|L|` to a Euclidean injective star immersion `g`.
  set g : Realization L → E := φ ∘ G ∘ j
  have hg : IsStarImmersion n g :=
    (hG.comp_realizationMap_of_injective _ (by
      rw [SimplicialMap.coe_ofMapLE]; exact f.injective)).isStarImmersion_extChartAt_comp
      (range_subset_iff.mpr hsrc)
  have hgi : Injective g := fun y y' hyy' => realizationMap_ofMapLE_injective f.injective hL
    (hGi (φ.injOn (hsrc y) (hsrc y') hyy'))
  have hgt (y) : g y ∈ φ.target := φ.map_source (hsrc y)
  have hφg (y) : φ.symm (g y) = G (j y) := φ.left_inv (hsrc y)
  -- Extend `g` over `P` in `E`, and the subdivision `JL` of `L` to a subdivision `J` of `K`.
  obtain ⟨JL, hJL, hJLf, N, V, KL, fM, fN, HL, hNf, hP', hNsp, hNP, hfM, hfN, hKL, hHL, hHLi,
    hHLM, hHLN, hHLr⟩ := hg.exists_isStarImmersion_comp_eq_and_range_eq_union hgi hP hlin
  have hHLt : range HL ⊆ φ.target := hHLr ▸ union_subset (range_subset_iff.mpr hgt) hPt
  obtain ⟨J, hJ, hJf, gψ, hgψ, hsq, hrange, hface, hQ⟩ := hext JL hJL hJLf
  set eJ := hJ.coordinateRealizationHomeomorph hJf
  -- Glue `G` read on `J` to `φ⁻¹` read on `KL`, along the copy of `JL` in both.
  have hcomp : (G ∘ eJ) ∘ (SimplicialMap.ofMapLE gψ hgψ).realizationMap =
      (φ.symm ∘ HL) ∘ fM.realizationMap := funext fun x' => by
    simp only [comp_apply]
    rw [← comp_apply (f := HL) (g := fM.realizationMap), hHLM, comp_apply, hφg]
    exact congrArg G (congrFun hsq x')
  obtain ⟨V', K'', fJ, fB, H', hfJ, hfB, hK'', hH', hH'i, hcJ, hcB, hH'r⟩ :=
    exists_isStarMImmersion_injective_range_eq_union hgψ hcomp
      (hJ.isStarMImmersion_comp_coordinateRealizationHomeomorph hJf hG)
      (hHL.isStarMImmersion_extChartAt_symm_comp hHLt) (hGi.comp eJ.injective)
      (fun z z' hzz' => hHLi (φ.symm.injOn (hHLt ⟨z, rfl⟩) (hHLt ⟨z', rfl⟩) hzz'))
      (fun _ _ hxz => mem_range_of_apply_eq hGi hsrc hPt hcov hsq hHLr hxz) hface
      (fun _ hτ hτM _ hz _ hρ _ hxρ hxz => mem_map_of_mem_preimage hcov hJ hJf hrange hface hPt hρ
        hxρ (apply_mem_space hNP hfM hfN hKL hHLN hτ hτM hz) hxz)
  have hlab : fJ ∘ gψ = fB ∘ fM := funext fun u => Subtype.ext <| by
    rw [comp_apply, comp_apply, hfJ, hfB, ← SimplicialMap.coe_ofMapLE gψ hgψ,
      ← SimplicialMap.realizationMap_vertex, ← SimplicialMap.realizationMap_vertex]
    exact congrFun hcomp (vertex _ u)
  have hNt := hNsp.trans (union_subset (range_subset_iff.mpr hgt) hPt)
  have hcN : H' ∘ (fB.comp fN).realizationMap = φ.symm ∘ N.realizationToAmbient := by
    rw [SimplicialMap.realizationMap_comp, ContinuousMap.coe_comp, ← comp_assoc, hcB, comp_assoc,
      hHLN]
  have hK''N (σ) (hσ : σ ∈ K'') := mem_map_or_mem_map_comp hgψ hK'' hKL hlab hσ
  refine ⟨J, hJ, hJf, N, V', K'', fJ, fB.comp fN, H', hQ, hNsp, hNf, hP', hNt, hfJ, fun w => ?_,
    hK''N, hH', hH'i, hcJ, hcN, ?_, fun T ℓ c hℓ hTℓ hGT =>
      iff_forall_mem_support_of_comp_eq hJ hJf hNt hK''N hcJ hcN hℓ hTℓ hGT⟩
  · rw [SimplicialMap.comp_apply, hfB, comp_apply, ← SimplicialMap.realizationMap_vertex,
      ← comp_apply (f := HL), hHLN, Geometry.SimplicialComplex.realizationToAmbient_vertex]
  · have hsub : φ.symm '' range g ⊆ range G :=
      image_subset_iff.mpr (range_subset_iff.mpr fun y => ⟨j y, (hφg y).symm⟩)
    rw [hH'r, eJ.surjective.range_comp, range_comp, hHLr, image_union, ← union_assoc,
      union_eq_left.mpr hsub]

end ManifoldExtension

open ManifoldExtension in
/-- **Extending an embedded complex over a polyhedron in a chart of a manifold.** Let
`G : |K| → M` be an injective `Cⁿ` star immersion of a complex on a finite vertex type into a `Cⁿ`
and `C¹` manifold modelled on a finite-dimensional real normed space, let `φ` be the extended
chart at `x₀`, and let `P` be a finite geometric complex with `|P|` in the chart target. Let `L` be
relabelled into `K` along `f`, through `j : |L| → |K|`, with `G ∘ j` landing in the chart source.
Suppose that every closed simplex of `K` whose image meets `φ⁻¹(|P|)` comes from `L`, and that
`φ ∘ G ∘ j` is linear in barycentric coordinates on every closed simplex of `L` whose image meets
`|P|`.

Then there are a finite subdivision `J` of the coordinate complex of `K`, a finite geometric
complex `N` in the chart target containing a subdivision of `P`, and a complex `K''` on points of
`M` whose faces are those of `J` and of `N`, relabelled along simplicial maps `fJ` and `fN`, with
an injective `Cⁿ` star immersion `H : |K''| → M` such that

* `H` restricts to `G`, read on `J` through the refinement homeomorphism, on the copy of `|J|`,
  and to `φ⁻¹` on the copy of `|N|`;
* the image of `H` is `G(|K|) ∪ φ⁻¹(|P|)`;
* if `G` meets a set `T`, read in the chart as the hyperplane `ℓ = c` bounding a half-space that
  contains the chart target, exactly at the points all of whose carrier vertices it sends into
  `T`, then so does `H`.

The vertices of `K''` are labelled by their images under `H`. -/
theorem IsStarMImmersion.exists_isStarMImmersion_comp_eq_and_range_eq_union [Finite ι]
    [FiniteDimensional ℝ E] [IsManifold I n M] [IsManifold I 1 M] {G : Realization K → M}
    (hG : IsStarMImmersion I n G) (hGi : Injective G) {x₀ : M}
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    (hsrc : ∀ y, G ((SimplicialMap.ofMapLE f hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    (hPt : P.space ⊆ (extChartAt I x₀).target)
    (hcov : ∀ σ : Face K, (∃ z, G (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map f)
    (hlin : ∀ σ : Face L,
      (∃ z, extChartAt I x₀ (G ((SimplicialMap.ofMapLE f hL).realizationMap
        (faceInclusion L σ z))) ∈ P.space) →
      ∀ z : StandardSimplex σ.val,
        extChartAt I x₀ (G ((SimplicialMap.ofMapLE f hL).realizationMap (faceInclusion L σ z))) =
          ∑ a : σ.val, z.val a •
            extChartAt I x₀ (G ((SimplicialMap.ofMapLE f hL).realizationMap (vertex L a)))) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (N : Geometry.SimplicialComplex ℝ E) (V : Set M)
      (K'' : AbstractSimplicialComplex V)
      (fJ : SimplicialMap J.vertexScheme.toPreAbstractSimplicialComplex
        K''.toPreAbstractSimplicialComplex)
      (fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
        K''.toPreAbstractSimplicialComplex)
      (H : Realization K'' → M),
      N.faces.Finite ∧
      (∃ P' : Geometry.SimplicialComplex ℝ E, P'.IsSubdivision P ∧ P'.faces ⊆ N.faces) ∧
      N.space ⊆ (extChartAt I x₀).target ∧
      (∀ v, (fJ v : M) = G (hJ.coordinateRealizationHomeomorph hJf (vertex _ v))) ∧
      (∀ w, (fN w : M) = (extChartAt I x₀).symm w) ∧
      (∀ σ ∈ K'', σ ∈ J.vertexScheme.toPreAbstractSimplicialComplex.map fJ ∨
        σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN) ∧
      IsStarMImmersion I n H ∧ Injective H ∧
      H ∘ fJ.realizationMap = G ∘ hJ.coordinateRealizationHomeomorph hJf ∧
      H ∘ fN.realizationMap = (extChartAt I x₀).symm ∘ N.realizationToAmbient ∧
      range H = range G ∪ (extChartAt I x₀).symm '' P.space ∧
      ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
        (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) →
        (∀ x, G x ∈ T ↔ ∀ v ∈ x.val.support, G (vertex K v) ∈ T) →
        ∀ x, H x ∈ T ↔ ∀ v ∈ x.val.support, H (vertex K'' v) ∈ T := by
  obtain ⟨J, hJ, hJf, N, V, K'', fJ, fN, H, -, -, h⟩ :=
    exists_isStarMImmersion_of_forall_exists_isSubdivision hG hGi hL hsrc hP hPt hcov hlin
      (fun _ _ _ => True) fun _ hJL hJLf => by
        obtain ⟨J, hJ, hJf, g, hg, h⟩ := hJL.exists_comp_realizationMap_ofMapLE_eq hL hJLf
        exact ⟨J, hJ, hJf, g, hg, h.1, h.2.1, h.2.2, trivial⟩
  exact ⟨J, hJ, hJf, N, V, K'', fJ, fN, H, h⟩

open ManifoldExtension in
/-- **Extending an embedded complex over a polyhedron in a chart, keeping a subcomplex away from
the chart.** In the situation of
`TauCeti.IsStarMImmersion.exists_isStarMImmersion_comp_eq_and_range_eq_union`, let moreover `B`
be relabelled into `K` along `fB`, through `j_B : |B| → |K|`, with no vertex in common with `L`,
for instance the full subcomplex on the vertices away from the chart. Then the extension can be
chosen with all the properties stated there, and so that it does not change `B`: there is an
injective map `gB` from the vertices of `B` to those of `K''`, relabelling `B` into `K''`, such
that

* `H` agrees with `G` on `B`: `H ∘ j''_B = G ∘ j_B`, where `j''_B` is the relabelling map of `gB`;
* the vertices of `K''` in the image of `gB` are those that `H` sends into `G(|B|)`;
* every face of `K''` whose vertices are in the image of `gB` is the image of a face of `B`.

So `B` survives the step as literally the same simplices with the same map. This is the step of
the construction of a smooth triangulation of a non-compact manifold which enlarges the embedded
complex inside one chart while keeping its part away from the chart, so that the complexes
stabilize near every point. -/
theorem IsStarMImmersion.exists_isStarMImmersion_comp_eq_and_range_eq_union_of_disjoint [Finite ι]
    [FiniteDimensional ℝ E] [IsManifold I n M] [IsManifold I 1 M] {G : Realization K → M}
    (hG : IsStarMImmersion I n G) (hGi : Injective G) {x₀ : M}
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    (hsrc : ∀ y, G ((SimplicialMap.ofMapLE f hL).realizationMap y) ∈ (extChartAt I x₀).source)
    {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    (hPt : P.space ⊆ (extChartAt I x₀).target)
    (hcov : ∀ σ : Face K, (∃ z, G (faceInclusion K σ z) ∈
        (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' P.space) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map f)
    (hlin : ∀ σ : Face L,
      (∃ z, extChartAt I x₀ (G ((SimplicialMap.ofMapLE f hL).realizationMap
        (faceInclusion L σ z))) ∈ P.space) →
      ∀ z : StandardSimplex σ.val,
        extChartAt I x₀ (G ((SimplicialMap.ofMapLE f hL).realizationMap (faceInclusion L σ z))) =
          ∑ a : σ.val, z.val a •
            extChartAt I x₀ (G ((SimplicialMap.ofMapLE f hL).realizationMap (vertex L a))))
    {β : Type*} {B : AbstractSimplicialComplex β} {fB : β ↪ ι}
    (hB : B.toPreAbstractSimplicialComplex.map fB ≤ K.toPreAbstractSimplicialComplex)
    (hLB : Disjoint (range f) (range fB)) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (N : Geometry.SimplicialComplex ℝ E) (V : Set M)
      (K'' : AbstractSimplicialComplex V)
      (fJ : SimplicialMap J.vertexScheme.toPreAbstractSimplicialComplex
        K''.toPreAbstractSimplicialComplex)
      (fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
        K''.toPreAbstractSimplicialComplex)
      (H : Realization K'' → M) (gB : β ↪ V)
      (hgB : B.toPreAbstractSimplicialComplex.map gB ≤ K''.toPreAbstractSimplicialComplex),
      H ∘ (SimplicialMap.ofMapLE gB hgB).realizationMap =
          G ∘ (SimplicialMap.ofMapLE fB hB).realizationMap ∧
      (∀ v, v ∈ range gB ↔
          H (vertex K'' v) ∈ range (G ∘ (SimplicialMap.ofMapLE fB hB).realizationMap)) ∧
      (∀ ρ ∈ K'', (ρ : Set V) ⊆ range gB → ρ ∈ B.toPreAbstractSimplicialComplex.map gB) ∧
      N.faces.Finite ∧
      (∃ P' : Geometry.SimplicialComplex ℝ E, P'.IsSubdivision P ∧ P'.faces ⊆ N.faces) ∧
      N.space ⊆ (extChartAt I x₀).target ∧
      (∀ v, (fJ v : M) = G (hJ.coordinateRealizationHomeomorph hJf (vertex _ v))) ∧
      (∀ w, (fN w : M) = (extChartAt I x₀).symm w) ∧
      (∀ σ ∈ K'', σ ∈ J.vertexScheme.toPreAbstractSimplicialComplex.map fJ ∨
        σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN) ∧
      IsStarMImmersion I n H ∧ Injective H ∧
      H ∘ fJ.realizationMap = G ∘ hJ.coordinateRealizationHomeomorph hJf ∧
      H ∘ fN.realizationMap = (extChartAt I x₀).symm ∘ N.realizationToAmbient ∧
      range H = range G ∪ (extChartAt I x₀).symm '' P.space ∧
      ∀ (T : Set M) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ w ∈ (extChartAt I x₀).target, c ≤ ℓ w) →
        (∀ y ∈ (extChartAt I x₀).source, y ∈ T ↔ ℓ (extChartAt I x₀ y) = c) →
        (∀ x, G x ∈ T ↔ ∀ v ∈ x.val.support, G (vertex K v) ∈ T) →
        ∀ x, H x ∈ T ↔ ∀ v ∈ x.val.support, H (vertex K'' v) ∈ T := by
  obtain ⟨J, hJ, hJf, N, V, K'', fJ, fN, H, ⟨g', hg', hsqB, -, hfaceB⟩, hNsp, hNf, hP', hNt,
      hfJ, hfN, hK'', hH, hHi, hHJ, hHN, hrest⟩ :=
    exists_isStarMImmersion_of_forall_exists_isSubdivision hG hGi hL hsrc hP hPt hcov hlin
      (fun J hJ hJf => ∃ (g' : β ↪ J.vertices)
        (hg' : B.toPreAbstractSimplicialComplex.map g' ≤
          J.vertexScheme.toPreAbstractSimplicialComplex),
        hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g' hg').realizationMap =
            (SimplicialMap.ofMapLE fB hB).realizationMap ∧
        (∀ v, v ∈ range g' ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
            range (SimplicialMap.ofMapLE fB hB).realizationMap) ∧
        ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g' →
          ρ ∈ B.toPreAbstractSimplicialComplex.map g')
      fun _ hJL hJLf => by
        obtain ⟨J, hJ, hJf, ⟨g, hg, h⟩, h'⟩ :=
          hJL.exists_comp_realizationMap_ofMapLE_eq_and_comp_eq_of_disjoint hL hJLf hB hLB
        exact ⟨J, hJ, hJf, g, hg, h.1, h.2.1, h.2.2, h'⟩
  obtain ⟨gB, hgB, hsq, hv, hface⟩ := exists_comp_realizationMap_ofMapLE_eq_of_disjoint hGi hsrc
    hcov hB hLB hsqB hfaceB hNt hNsp hfJ hfN hK'' hHi hHJ
  exact ⟨J, hJ, hJf, N, V, K'', fJ, fN, H, gB, hgB, hsq, hv, hface, hNf, hP', hNt, hfJ, hfN, hK'',
    hH, hHi, hHJ, hHN, hrest⟩

end TauCeti
