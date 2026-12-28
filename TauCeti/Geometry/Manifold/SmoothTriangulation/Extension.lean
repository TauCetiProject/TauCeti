/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Fitting
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Glue
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Refinement

/-!
# Extending an embedded complex over a polyhedron in a chart

Let `f : |K| → E` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex on a finite vertex
type into a finite-dimensional real normed space, for instance a smooth triangulation of part of a
manifold read in a coordinate chart, and let `P` be a finite geometric complex in `E`, for instance
a simplex of the chart still to be triangulated. This file shows that, on every fine edgewise
subdivision `K'` of `K`, after a small perturbation `f' : |K'| → E` of `f` near `|P|`, the embedded
complex and `|P|` together are again one embedded complex: there is a finite complex `K''` and an
injective star immersion `H : |K''| → E` of class `min n ∞` with image `f'(|K'|) ∪ |P|`, which
restricts to `f'` on a subdivision of the coordinate complex of `K'` and to the inclusion on a
geometric complex `N`.
The complex `N` contains a subdivision of `P`, and `|N| ⊆ f'(|K'|) ∪ |P|`. This is the step of
Whitehead's and Munkres' construction of a smooth triangulation which enlarges the triangulated
part of a manifold inside one coordinate chart.

It assembles four steps. The perturbation makes `f` linear on the closed simplices meeting `|P|`,
and fits it together with `|P|` along a subcomplex `L` on which it is linear
(`TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_space_eq_union`). A finite
subdivision `M` of the coordinate complex of `K'` induces the triangulation of `f'(|L|)` chosen
there (`AbstractSimplicialComplex.exists_isSubdivision_map_restrict_eq`), and `f'` read on `M` is
again an injective star immersion
(`Geometry.SimplicialComplex.IsSubdivision.isStarImmersion_comp_coordinateRealizationHomeomorph`,
proved for this purpose in `TauCeti.Geometry.Manifold.SmoothTriangulation.Refinement`). Finally
the polyhedral gluing `TauCeti.exists_isStarImmersion_injective_range_eq_union` glues it to the
triangulation of `f'(|L|) ∪ |P|`. What has to be checked for the gluing is that the faces of `M`
over `|L|` are rectilinear, and that the closed star of a point of `M` sent into `|P|` lies over
`|L|`: every closed simplex of `K'` containing such a point meets `|P|`, so lies in `L`.

## Main results

* `TauCeti.IsStarImmersion.exists_isStarImmersion_comp_eq_and_range_eq_union`: an injective star
  immersion which is linear on the closed simplices meeting a finite polyhedron `P` extends, after
  a subdivision, to an injective star immersion of one complex with image its own image union
  `|P|`.
* `TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_comp_eq_and_range_eq_union`: on every
  fine edgewise subdivision, an injective `Cⁿ` star immersion can be perturbed near a finite
  polyhedron `P` so that it extends in this way.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together triangulations, Theorems 10.5–10.6).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

noncomputable section

open Set Function Filter AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open scoped ContDiff

namespace TauCeti

attribute [local instance] Classical.decEq

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : AbstractSimplicialComplex ι}
  {n : WithTop ℕ∞}

namespace Extension

/-! ### Faces of the subdivision over the subcomplex -/

section Subdivision

variable {L : AbstractSimplicialComplex ι} (hL : L ≤ K)
  {M : Geometry.SimplicialComplex ℝ (ι → ℝ)}
  (hM : M.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
  (hMf : M.faces.Finite)

/-- Over a subcomplex `L` on which `g` is the linear extension of its vertex values, `g` is the
linear map `Fintype.linearCombination` of the vertex values applied to the coordinate vector. -/
private theorem apply_eq_linearCombination [Fintype ι] {g : Realization K → E}
    (hcomp : g ∘ realizationMap hL = L.linearExtension (g ∘ vertex K)) (y : Realization K)
    (hy : y.val.support ∈ L) :
    g y = Fintype.linearCombination ℝ (g ∘ vertex K) ⇑y.val := by
  obtain ⟨z, rfl⟩ := (mem_range_realizationMap hL y).2 hy
  rw [← comp_apply (f := g), hcomp, linearExtension_apply, realizationMap_val,
    ← Finsupp.linearCombination_eq_fintype_linearCombination_apply,
    Finsupp.linearEquivFunOnFinite_symm_coe]

/-- If a point of the subdivision lies over `L`, so do the vertices of its carrier. -/
private theorem support_vertex_mem (x : Realization M.vertexScheme)
    (hx : (hM.coordinateRealizationHomeomorph hMf x).val.support ∈ L) {v : M.vertices}
    (hv : v ∈ x.val.support) :
    (hM.coordinateRealizationHomeomorph hMf (vertex _ v)).val.support ∈ L :=
  (L.isRelLowerSet_faces hx).2
    (hM.support_coordinateRealizationHomeomorph_subset hMf (by
      rwa [support_vertex, Finset.singleton_subset_iff]))
    (support_nonempty K _)

variable {g : Realization K → E} (hcomp : g ∘ realizationMap hL = L.linearExtension (g ∘ vertex K))

include hcomp in
/-- At a vertex of the subdivision over `L`, the map read on the subdivision is the linear map
`Fintype.linearCombination` of the vertex values of `g` applied to that vertex. -/
private theorem apply_vertex_eq [Fintype ι] {v : M.vertices}
    (hv : (hM.coordinateRealizationHomeomorph hMf (vertex _ v)).val.support ∈ L) :
    g (hM.coordinateRealizationHomeomorph hMf (vertex _ v)) =
      Fintype.linearCombination ℝ (g ∘ vertex K) v := by
  rw [apply_eq_linearCombination hL hcomp _ hv,
    Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply,
    Geometry.SimplicialComplex.realizationToAmbient_vertex]

include hcomp in
/-- At a point of the subdivision over `L`, the map read on the subdivision is linear in the
barycentric coordinates of the subdivision. -/
private theorem apply_eq_linearExtension [Finite ι] (x : Realization M.vertexScheme)
    (hx : (hM.coordinateRealizationHomeomorph hMf x).val.support ∈ L) :
    (g ∘ hM.coordinateRealizationHomeomorph hMf) x =
      M.vertexScheme.linearExtension (g ∘ hM.coordinateRealizationHomeomorph hMf ∘ vertex _) x := by
  have := Fintype.ofFinite ι
  rw [comp_apply, apply_eq_linearCombination hL hcomp _ hx,
    Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply,
    Geometry.SimplicialComplex.realizationToAmbient_apply, Finsupp.apply_linearCombination,
    linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun v hv => ?_
  rw [comp_apply, comp_apply, comp_apply,
    apply_vertex_eq hL hM hMf hcomp (support_vertex_mem hM hMf x hx hv)]

variable [Fintype ι] {J : Geometry.SimplicialComplex ℝ E}
  {hΦ : InjOn (Fintype.linearCombination ℝ (g ∘ vertex K))
    (M.restrict (L.imageComplex _ (injective_linearExtension_single L)).space).space}
  {haff : ∀ s ∈ (M.restrict (L.imageComplex _ (injective_linearExtension_single L)).space).faces,
    ∃ φ : (ι → ℝ) →ᵃ[ℝ] E, EqOn (Fintype.linearCombination ℝ (g ∘ vertex K)) φ
      (convexHull ℝ (s : Set (ι → ℝ)))}
  (hMJ : (M.restrict (L.imageComplex _ (injective_linearExtension_single L)).space).map
    (Fintype.linearCombination ℝ (g ∘ vertex K)) hΦ haff = J)

include hcomp in
/-- The image under `Fintype.linearCombination` of the vertex values of a face of the subdivision
over `L` is its image under the map read on the subdivision. -/
private theorem coe_image_eq_image (ρ : Finset M.vertices)
    (hρ : ∀ v ∈ ρ, (hM.coordinateRealizationHomeomorph hMf (vertex _ v)).val.support ∈ L) :
    (ρ.image (g ∘ hM.coordinateRealizationHomeomorph hMf ∘ vertex _) : Set E) =
      Fintype.linearCombination ℝ (g ∘ vertex K) ''
        (ρ.map (Embedding.subtype (· ∈ M.vertices)) : Set (ι → ℝ)) := by
  rw [Finset.coe_image, Finset.coe_map, ← image_comp]
  exact image_congr fun v hv => apply_vertex_eq hL hM hMf hcomp (hρ v hv)

include hcomp hMJ in
/-- A face of the subdivision all of whose vertices lie over `L` is sent onto a face of `J`. -/
private theorem image_mem_faces {ρ : Finset M.vertices} (hρM : ρ ∈ M.vertexScheme)
    (hρ : ∀ v ∈ ρ, (hM.coordinateRealizationHomeomorph hMf (vertex _ v)).val.support ∈ L) :
    ρ.image (g ∘ hM.coordinateRealizationHomeomorph hMf ∘ vertex _) ∈ J.faces := by
  rw [← hMJ, Geometry.SimplicialComplex.mem_map_faces]
  refine ⟨_, Geometry.SimplicialComplex.mem_restrict_faces.2
    ⟨Geometry.SimplicialComplex.mem_vertexScheme_iff.mp hρM, ?_⟩,
    (coe_image_eq_image hL hM hMf hcomp ρ hρ).symm⟩
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hw)
  have := coe_mem_space_imageComplex_single_iff (L := L)
    (hM.coordinateRealizationHomeomorph hMf (vertex _ v))
  rw [Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply,
    Geometry.SimplicialComplex.realizationToAmbient_vertex] at this
  exact this.2 (hρ v hv)

include hcomp hMJ in
/-- Every face of `J` is the image of a face of the subdivision whose closed simplex lies over
`L`. -/
private theorem exists_image_eq_of_mem_faces
    (hMsub : Geometry.SimplicialComplex.IsSubdivision
      (M.restrict (L.imageComplex _ (injective_linearExtension_single L)).space)
      (L.imageComplex _ (injective_linearExtension_single L)))
    {τ : Finset E} (hτ : τ ∈ J.faces) :
    ∃ ρ ∈ M.vertexScheme,
      convexHull ℝ (ρ.map (Embedding.subtype (· ∈ M.vertices)) : Set (ι → ℝ)) ⊆
        (L.imageComplex _ (injective_linearExtension_single L)).space ∧
      ρ.image (g ∘ hM.coordinateRealizationHomeomorph hMf ∘ vertex _) = τ := by
  rw [← hMJ, Geometry.SimplicialComplex.mem_map_faces] at hτ
  obtain ⟨s, hs, hsτ⟩ := hτ
  obtain ⟨ρ, hρM, rfl⟩ :=
    Geometry.SimplicialComplex.mem_faces_iff_exists_mem_vertexScheme.mp
      (Geometry.SimplicialComplex.mem_restrict_faces.1 hs).1
  have hconv := hMsub.space_eq ▸ Geometry.SimplicialComplex.convexHull_subset_space hs
  refine ⟨ρ, hρM, hconv, Finset.coe_injective ?_⟩
  rw [coe_image_eq_image hL hM hMf hcomp ρ fun v hv => ?_, hsτ]
  rw [← coe_mem_space_imageComplex_single_iff,
    Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply,
    Geometry.SimplicialComplex.realizationToAmbient_vertex]
  exact hconv (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hv)))

/-! ### The hypotheses of the polyhedral gluing -/

variable {P P' N : Geometry.SimplicialComplex ℝ E}

omit [Fintype ι] in
include hM in
/-- If a point of a closed simplex `ρ` of the subdivision is sent into `|P|`, the whole closed
simplex lies over `L`, when `L` contains every face of `K` whose closed simplex meets `|P|` under
`g`. -/
private theorem support_mem_of_support_subset
    (hmeet : ∀ σ : Face K, (∃ x : StandardSimplex σ.val, g (faceInclusion K σ x) ∈ P.space) →
      σ.val ∈ L)
    {ρ : Finset M.vertices} (hρ : ρ ∈ M.vertexScheme) {x : Realization M.vertexScheme}
    (hxρ : x.val.support ⊆ ρ) (hxP : g (hM.coordinateRealizationHomeomorph hMf x) ∈ P.space)
    {y : Realization M.vertexScheme} (hyρ : y.val.support ⊆ ρ) :
    (hM.coordinateRealizationHomeomorph hMf y).val.support ∈ L := by
  set e := hM.coordinateRealizationHomeomorph hMf
  obtain ⟨σ, hσ⟩ := hM.exists_face_support_subset_coordinateRealizationHomeomorph hMf ⟨ρ, hρ⟩
  -- The closed simplex of `ρ` is carried into the closed simplex of `σ`, which meets `|P|`.
  have hin (z : Realization M.vertexScheme) (hz : z.val.support ⊆ ρ) : (e z).val.support ⊆ σ := by
    simpa only [faceInclusion_mk_val] using
      hσ ⟨z.val, Realization.mem_convexHull_of_support_subset _ z hz⟩
  have hσL : σ.val ∈ L := hmeet σ
    ⟨⟨(e x).val, Realization.mem_convexHull_of_support_subset K _ (hin x hxρ)⟩, by
      rwa [faceInclusion_mk_val]⟩
  exact (L.isRelLowerSet_faces hσL).2 (hin y hyρ) (support_nonempty K _)

include hcomp hMJ in
/-- The map read on the subdivision is linear at every point whose carrier is sent onto a face of
the fitted complex `N`, whose faces are those of `J` and of a subdivision `P'` of `P`. -/
private theorem apply_eq_linearExtension_of_image_mem_faces (hgi : Injective g)
    (hmeet : ∀ σ : Face K, (∃ x : StandardSimplex σ.val, g (faceInclusion K σ x) ∈ P.space) →
      σ.val ∈ L)
    (hMsub : Geometry.SimplicialComplex.IsSubdivision
      (M.restrict (L.imageComplex _ (injective_linearExtension_single L)).space)
      (L.imageComplex _ (injective_linearExtension_single L)))
    (hN : N.faces = J.faces ∪ P'.faces) (hP' : P'.IsSubdivision P) (x : Realization M.vertexScheme)
    (hx : x.val.support.image ((g ∘ hM.coordinateRealizationHomeomorph hMf) ∘ vertex _) ∈
      N.faces) :
    (g ∘ hM.coordinateRealizationHomeomorph hMf) x =
      M.vertexScheme.linearExtension ((g ∘ hM.coordinateRealizationHomeomorph hMf) ∘ vertex _)
        x := by
  refine apply_eq_linearExtension hL hM hMf hcomp x ?_
  rw [hN] at hx
  rcases hx with hx | hx
  · -- The carrier of `x` is a face of `M` over `L`, by injectivity of `g` read on `M`.
    obtain ⟨ρ, -, hconv, hρ⟩ := exists_image_eq_of_mem_faces hL hM hMf hcomp hMJ hMsub hx
    rw [Finset.image_injective ((hgi.comp (hM.coordinateRealizationHomeomorph hMf).injective).comp
      (vertex_injective _)) hρ] at hconv
    rw [← coe_mem_space_imageComplex_single_iff,
      Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply]
    exact hconv ((Geometry.SimplicialComplex.realizationToAmbient_mem_convexHull_map_iff
      ⟨_, support_mem _ x⟩ x).2 subset_rfl)
  · -- A vertex of the carrier of `x` is sent into `|P|`.
    obtain ⟨v, hv⟩ := support_nonempty _ x
    refine support_mem_of_support_subset hM hMf hmeet (support_mem _ x)
      (x := vertex _ v) (by rwa [support_vertex, Finset.singleton_subset_iff]) ?_ subset_rfl
    exact hP'.space_eq ▸ Geometry.SimplicialComplex.convexHull_subset_space hx
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)))

omit [Fintype ι] in
include hL hcomp in
/-- A point of the subdivision sent into the fitted polyhedron `|N|` lies over `L`, when `g(|K|)`
meets `|N|` exactly in `g(|L|)`. -/
private theorem support_mem_of_mem_space (hgi : Injective g)
    (hrange : range g ∩ N.space = range (L.linearExtension (g ∘ vertex K)))
    {x : Realization M.vertexScheme} (hx : g (hM.coordinateRealizationHomeomorph hMf x) ∈ N.space) :
    (hM.coordinateRealizationHomeomorph hMf x).val.support ∈ L := by
  have hmem : g (hM.coordinateRealizationHomeomorph hMf x) ∈ range g ∩ N.space := ⟨⟨_, rfl⟩, hx⟩
  rw [hrange, ← hcomp] at hmem
  obtain ⟨z, hz⟩ := hmem
  rw [← hgi hz]
  exact (mem_range_realizationMap hL _).1 ⟨z, rfl⟩

end Subdivision

end Extension

open Extension in
/-- **Extending an embedded complex over a polyhedron.** Let `g : |K| → E` be an injective `Cⁿ`
star immersion of a complex on a finite vertex type into a finite-dimensional real normed space,
and `P` a finite geometric complex in `E`, and suppose that `g` is linear in barycentric
coordinates on every closed simplex whose image meets `|P|`. Then there are a finite subdivision
`M` of the coordinate complex of `K`, a finite geometric complex `N` in `E` containing a
subdivision of `P` with `|N| ⊆ g(|K|) ∪ |P|`, each of whose faces is the image of a face of `M` or
has its closed simplex in `|P|`, and a complex `K''` on points of `E` whose faces are
those of `M` and of `N`, relabelled along simplicial maps `fM` and `fN`, with an injective `Cⁿ`
star immersion `H : |K''| → E` such that

* `H` restricts to `g`, read on `M` through the refinement homeomorphism, on the copy of `|M|`,
  and to the comparison map of `N` on the copy of `|N|`;
* the image of `H` is `g(|K|) ∪ |P|`.

The vertices of `K''` are labelled by their images under `H`. -/
theorem IsStarImmersion.exists_isStarImmersion_comp_eq_and_range_eq_union [Finite ι]
    [FiniteDimensional ℝ E] {g : Realization K → E} (hg : IsStarImmersion n g)
    (hgi : Injective g) {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite)
    (hlin : ∀ σ : Face K, (∃ x : StandardSimplex σ.val, g (faceInclusion K σ x) ∈ P.space) →
      ∀ x : StandardSimplex σ.val,
        g (faceInclusion K σ x) = ∑ a : σ.val, x.val a • g (vertex K a)) :
    ∃ (M : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hM : M.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hMf : M.faces.Finite) (N : Geometry.SimplicialComplex ℝ E) (V : Set E)
      (K'' : AbstractSimplicialComplex V)
      (fM : SimplicialMap M.vertexScheme.toPreAbstractSimplicialComplex
        K''.toPreAbstractSimplicialComplex)
      (fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
        K''.toPreAbstractSimplicialComplex)
      (H : Realization K'' → E),
      N.faces.Finite ∧
      (∃ P' : Geometry.SimplicialComplex ℝ E, P'.IsSubdivision P ∧ P'.faces ⊆ N.faces) ∧
      N.space ⊆ range g ∪ P.space ∧
      (∀ τ ∈ N.faces, (∃ ρ ∈ M.vertexScheme,
          ρ.image (g ∘ hM.coordinateRealizationHomeomorph hMf ∘ vertex _) = τ) ∨
        convexHull ℝ (τ : Set E) ⊆ P.space) ∧
      (∀ v, (fM v : E) = g (hM.coordinateRealizationHomeomorph hMf (vertex _ v))) ∧
      (∀ w, (fN w : E) = w) ∧
      (∀ σ ∈ K'', σ ∈ M.vertexScheme.toPreAbstractSimplicialComplex.map fM ∨
        σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN) ∧
      IsStarImmersion n H ∧ Injective H ∧
      H ∘ fM.realizationMap = g ∘ hM.coordinateRealizationHomeomorph hMf ∧
      H ∘ fN.realizationMap = N.realizationToAmbient ∧
      range H = range g ∪ P.space := by
  have := Fintype.ofFinite ι
  obtain ⟨L, hL, hp, hmeet, hcomp, J, P', N, hJ, hP', hN, hNfin, hNspace, hrange⟩ :=
    exists_space_eq_range_linearExtension_union hgi hP hlin
  obtain ⟨M, hM, hMf, hMsub, hΦ, haff, hMJ⟩ :=
    exists_isSubdivision_map_restrict_eq hL hp hJ (hNfin.subset (hN ▸ subset_union_left))
  set e := hM.coordinateRealizationHomeomorph hMf
  have hGi : Injective (g ∘ e) := hgi.comp e.injective
  have hJN {τ : Finset E} (hτ : τ ∈ J.faces) : τ ∈ N.faces := hN ▸ Or.inl hτ
  have hP'P {τ : Finset E} (hτ : τ ∈ P'.faces) : convexHull ℝ (τ : Set E) ⊆ P.space :=
    hP'.space_eq ▸ Geometry.SimplicialComplex.convexHull_subset_space hτ
  have hgL : range (L.linearExtension (g ∘ vertex K)) ⊆ range g :=
    hcomp ▸ range_comp_subset_range _ _
  -- The three hypotheses of the polyhedral gluing, for `g` read on `M` and the complex `N`.
  have hseam (x : Realization M.vertexScheme) (hx : (g ∘ e) x ∈ N.space) :
      x.val.support.image ((g ∘ e) ∘ vertex _) ∈ N.faces :=
    hJN <| image_mem_faces hL hM hMf hcomp hMJ (support_mem _ x) fun _ hv =>
      support_vertex_mem hM hMf x (support_mem_of_mem_space hL hM hMf hcomp hgi hrange hx) hv
  have hstar (x : Realization M.vertexScheme) (τ : Finset E) (hτ : τ ∈ N.faces)
      (hxτ : (g ∘ e) x ∈ convexHull ℝ (τ : Set E))
      (hnot : ∀ ρ ∈ M.vertexScheme, ρ.image ((g ∘ e) ∘ vertex _) ≠ τ) (ρ : Finset M.vertices)
      (hρ : ρ ∈ M.vertexScheme) (hxρ : x.val.support ⊆ ρ) :
      ρ.image ((g ∘ e) ∘ vertex _) ∈ N.faces := by
    rw [hN] at hτ
    rcases hτ with hτ | hτ
    · obtain ⟨ρ', hρ', -, hρ'τ⟩ := exists_image_eq_of_mem_faces hL hM hMf hcomp hMJ hMsub hτ
      exact absurd hρ'τ (hnot ρ' hρ')
    · exact hJN <| image_mem_faces hL hM hMf hcomp hMJ hρ fun v hv =>
        support_mem_of_support_subset hM hMf hmeet hρ hxρ (hP'P hτ hxτ)
          (by rwa [support_vertex, Finset.singleton_subset_iff])
  obtain ⟨K'', fM, fN, H, hfM, hfN, hcov, hH, hHi, hHM, hHN, hHr⟩ :=
    exists_isStarImmersion_injective_range_eq_union
      (hM.isStarImmersion_comp_coordinateRealizationHomeomorph hMf hg) hGi
      (apply_eq_linearExtension_of_image_mem_faces hL hM hMf hcomp hMJ hgi hmeet hMsub hN hP')
      hseam hstar
  refine ⟨M, hM, hMf, N, _, K'', fM, fN, H, hNfin, ⟨P', hP', hN ▸ subset_union_right⟩, ?_,
    fun τ hτ => ?_, hfM, hfN, hcov, hH, hHi, hHM, hHN, ?_⟩
  · rw [hNspace]
    exact union_subset_union_left _ hgL
  · -- A face of `N` is either the image of a face of `M` or a face of the subdivision of `P`.
    rw [hN] at hτ
    rcases hτ with hτ | hτ
    · obtain ⟨ρ, hρ, -, hρτ⟩ := exists_image_eq_of_mem_faces hL hM hMf hcomp hMJ hMsub hτ
      exact Or.inl ⟨ρ, hρ, hρτ⟩
    · exact Or.inr (hP'P hτ)
  · rw [hHr, e.surjective.range_comp, hNspace, ← union_assoc, union_eq_left.2 hgL]

namespace IsStarImmersion

variable {f : Realization K → E}

/-- **Extending an embedded complex over a polyhedron in a chart.** Let `f` be an injective `Cⁿ`
star immersion, `1 ≤ n`, of a complex `K` on a finite vertex type into a finite-dimensional real
normed space, let `P` be a finite geometric complex with `|P|` contained in an open set `U`, and
let `ε > 0`. For all sufficiently large `k`, the `k`-th edgewise subdivision `K'` of `K` has an
injective star immersion `g` of class `min n ∞`, within `ε` of `f ∘ π` and equal to `f ∘ π` at
every point that `f ∘ π` sends outside `U`, where `π` is the canonical map onto `|K|`, which extends
over `|P|`: there are a finite subdivision `M` of the coordinate complex of `K'`, a finite geometric
complex `N` containing a subdivision of `P` with `|N| ⊆ g(|K'|) ∪ |P|`, each of whose faces is
the image of a face of `M` or has its closed simplex in `|P|`, and an injective star
immersion `H` of class `min n ∞` of a complex whose faces are those of `M` and of `N`, restricting
to `g` read on `M` and to the comparison map of `N`, with image `g(|K'|) ∪ |P|`. -/
theorem eventually_exists_isStarImmersion_comp_eq_and_range_eq_union
    [Finite ι] [LinearOrder ι] [FiniteDimensional ℝ E] (h : IsStarImmersion n f) (hn : 1 ≤ n)
    (hf : Injective f) {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite) {U : Set E}
    (hU : IsOpen U) (hPU : P.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ g : Realization (K.edgewiseSubdivision k) → E,
      IsStarImmersion (min n ∞) g ∧ Injective g ∧
      (∀ x, ‖g x - f (edgewiseSubdivisionRealizationMap K k x)‖ < ε) ∧
      (∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∉ U →
        g x = f (edgewiseSubdivisionRealizationMap K k x)) ∧
      -- The refinement homeomorphism is stated for the classical decidable equality on vertices.
      ∃ (M : Geometry.SimplicialComplex ℝ (_ → ℝ))
        (hM : M.IsSubdivision ((K.edgewiseSubdivision k).imageComplex _
          (@injective_linearExtension_single _ _ (Classical.decEq _))))
        (hMf : M.faces.Finite) (N : Geometry.SimplicialComplex ℝ E) (V : Set E)
        (K'' : AbstractSimplicialComplex V)
        (fM : SimplicialMap M.vertexScheme.toPreAbstractSimplicialComplex
          K''.toPreAbstractSimplicialComplex)
        (fN : SimplicialMap N.vertexScheme.toPreAbstractSimplicialComplex
          K''.toPreAbstractSimplicialComplex)
        (H : Realization K'' → E),
        N.faces.Finite ∧
        (∃ P' : Geometry.SimplicialComplex ℝ E, P'.IsSubdivision P ∧ P'.faces ⊆ N.faces) ∧
        N.space ⊆ range g ∪ P.space ∧
        (∀ τ ∈ N.faces, (∃ ρ ∈ M.vertexScheme,
            ρ.image (g ∘ hM.coordinateRealizationHomeomorph hMf ∘ vertex _) = τ) ∨
          convexHull ℝ (τ : Set E) ⊆ P.space) ∧
        (∀ v, (fM v : E) = g (hM.coordinateRealizationHomeomorph hMf (vertex _ v))) ∧
        (∀ w, (fN w : E) = w) ∧
        (∀ σ ∈ K'', σ ∈ M.vertexScheme.toPreAbstractSimplicialComplex.map fM ∨
          σ ∈ N.vertexScheme.toPreAbstractSimplicialComplex.map fN) ∧
        IsStarImmersion (min n ∞) H ∧ Injective H ∧
        H ∘ fM.realizationMap = g ∘ hM.coordinateRealizationHomeomorph hMf ∧
        H ∘ fN.realizationMap = N.realizationToAmbient ∧
        range H = range g ∪ P.space := by
  filter_upwards [h.eventually_exists_isStarImmersion_and_injective_and_eq_sum hn hf
    (Geometry.SimplicialComplex.isCompact_space_of_finite hP) hU hPU hε]
    with k ⟨g, hsi, hinj, hclose, hout, hlin, _⟩
  exact ⟨g, hsi, hinj, hclose, hout,
    hsi.exists_isStarImmersion_comp_eq_and_range_eq_union hinj hP hlin⟩

end IsStarImmersion

end TauCeti
