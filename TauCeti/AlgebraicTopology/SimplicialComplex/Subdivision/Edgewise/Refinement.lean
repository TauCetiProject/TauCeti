/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex.VertexScheme
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Refinement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Realization
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph

/-!
# Edgewise subdivisions as geometric refinements

Placing every vertex `u` of the `k`-th edgewise subdivision of `K` at its point
`edgewisePoint u`, read in the coordinate space `ι → ℝ`, realizes the edgewise subdivision as a
geometric simplicial complex there. For `k ≠ 0` it is a subdivision of the coordinate complex of
`K` (`AbstractSimplicialComplex.isSubdivision_imageComplex_edgewisePoint`), and its refinement
homeomorphism onto `|K|` is the edgewise realization map, read through the relabelling of each
vertex `u` by its point
(`AbstractSimplicialComplex.imageComplexVertexEmbedding`,
`coordinateRealizationHomeomorph_comp_realizationMap_imageComplexVertexEmbedding`).

Combined with the relative subdivision theorem
`Geometry.SimplicialComplex.IsSubdivision.exists_comp_realizationMap_ofMapLE_eq`, this subdivides a
complex edgewise over a subcomplex only. Let `L` be relabelled into a complex `K` on a finite
vertex type along an injective vertex map, for instance a subcomplex. Then the `k`-th edgewise
subdivision of `L` extends to a finite subdivision `J` of the coordinate complex of `K`: the
vertices of the edgewise subdivision of `L` relabel into those of `J`, compatibly with the
refinement homeomorphism of `J`, the edgewise realization map of `L` and the relabelling of `L`,
and the faces of `J` over `|L|` are exactly the relabelled faces of the edgewise subdivision of `L`
(`AbstractSimplicialComplex.exists_comp_realizationMap_edgewiseSubdivision_eq`). Outside `|L|`
the refinement `J` is arbitrary, except that it can be made to keep a second relabelled
subcomplex `L'` whose vertices are not vertices of `L`: the faces of `J` over `|L'|` are then
exactly the relabelled faces of `L'`
(`AbstractSimplicialComplex.exists_comp_realizationMap_edgewiseSubdivision_eq_of_disjoint`, from
`Geometry.SimplicialComplex.IsSubdivision.exists_comp_realizationMap_ofMapLE_eq_of_disjoint`).

In the construction of a smooth triangulation of a non-compact manifold
(Munkres, *Elementary Differential Topology*, proof of Theorem 10.6), each chart step must change
the embedded complex only near the new chart, so that the complex stabilizes near every point. The
perturbations of a chart step are made on fine edgewise subdivisions; this file provides the
subdivision of the whole complex which is edgewise exactly over the part of the complex near the
chart, and unchanged on a part away from it.

## Main results

* `AbstractSimplicialComplex.injective_linearExtension_edgewisePoint`: the edgewise points of the
  vertices of the edgewise subdivision have injective linear extension, so they span a geometric
  complex in the coordinate space.
* `AbstractSimplicialComplex.isSubdivision_imageComplex_edgewisePoint`: for `k ≠ 0` that geometric
  complex subdivides the coordinate complex of `K`.
* `coordinateRealizationHomeomorph_comp_realizationMap_imageComplexVertexEmbedding`: its
  refinement homeomorphism is the edgewise realization map.
* `AbstractSimplicialComplex.exists_comp_realizationMap_edgewiseSubdivision_eq`: the edgewise
  subdivision of a relabelled subcomplex extends to a finite subdivision of the coordinate complex
  of the whole complex.
* `AbstractSimplicialComplex.exists_comp_realizationMap_edgewiseSubdivision_eq_of_disjoint`: the
  extension can keep a relabelled subcomplex with no vertex in common with the subdivided one.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Theorem 10.6.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public section

noncomputable section

open Set Function TauCeti
open _root_.PreAbstractSimplicialComplex (SimplicialMap)

namespace AbstractSimplicialComplex

attribute [local instance] Classical.decEq

section Geometric

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {k : ℕ}

/-- Read in the coordinate space `ι → ℝ`, the linear extension of the edgewise points of the
vertices of the edgewise subdivision is the edgewise realization map. -/
@[simp]
theorem linearExtension_edgewisePoint_apply (x : Realization (K.edgewiseSubdivision k)) :
    (K.edgewiseSubdivision k).linearExtension (fun u => (edgewisePoint u.val : ι → ℝ)) x =
      ⇑(edgewiseSubdivisionRealizationMap K k x).val := by
  rw [linearExtension_apply, edgewiseSubdivisionRealizationMap_val,
    ← Finsupp.lcoeFun_apply (R := ℝ), Finsupp.apply_linearCombination]
  simp only [Function.comp_def, Finsupp.lcoeFun_apply]

variable (K k) in
/-- The edgewise points of the vertices of the edgewise subdivision, read in the coordinate space
`ι → ℝ`, have injective linear extension over the realization of the subdivision. -/
theorem injective_linearExtension_edgewisePoint :
    Injective ((K.edgewiseSubdivision k).linearExtension
      fun u => (edgewisePoint u.val : ι → ℝ)) := by
  intro x y hxy
  rw [linearExtension_edgewisePoint_apply, linearExtension_edgewisePoint_apply] at hxy
  exact edgewiseSubdivisionRealizationMap_injective (Subtype.ext (DFunLike.coe_injective hxy))

/-- **The edgewise subdivision is a geometric subdivision.** For `k ≠ 0`, the geometric complex
in `ι → ℝ` spanned by the edgewise points of the vertices of the `k`-th edgewise subdivision of
`K` subdivides the coordinate complex of `K`: it has the same polyhedron, and each of its simplices
lies in a simplex of the coordinate complex. -/
theorem isSubdivision_imageComplex_edgewisePoint (hk : k ≠ 0) :
    ((K.edgewiseSubdivision k).imageComplex _
        (injective_linearExtension_edgewisePoint K k)).IsSubdivision
      (K.imageComplex _ (injective_linearExtension_single K)) where
  space_eq := by
    rw [space_imageComplex, space_imageComplex,
      ← (edgewiseSubdivisionRealizationMap_surjective (K := K) hk).range_comp]
    congr 1
    funext x
    rw [comp_apply, linearExtension_single_apply, linearExtension_edgewisePoint_apply]
  exists_convexHull_subset := by
    intro s hs
    obtain ⟨ρ, hρ, hρs⟩ := mem_imageComplex_faces.mp hs
    have hσ := mem_toPreAbstractSimplicialComplex.mp
      (PreAbstractSimplicialComplex.biUnion_image_mem_of_mem_edgewiseSubdivision hρ)
    refine ⟨_, mem_imageComplex_faces.mpr ⟨_, hσ, (Finset.coe_image (f := fun v : ι =>
      (Pi.single v (1 : ℝ) : ι → ℝ))).symm⟩, ?_⟩
    rw [← hρs, Finset.coe_image]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨u, hu, rfl⟩
    have h := coe_mem_convexHull_support (edgewiseSubdivisionRealizationMap K k (vertex _ u))
    rw [edgewiseSubdivisionRealizationMap_vertex, support_edgewisePoint] at h
    refine convexHull_mono (image_mono ?_) h
    -- The two sets of entries of `u` are built with different decidable equality instances on
    -- `ι`, which their coercions to sets forget.
    simp only [Finset.coe_biUnion, Finset.coe_image]
    exact subset_biUnion_of_mem (u := fun u : K.EdgewiseVertex k => u.val '' _) hu

/-- **The refinement homeomorphism of the geometric edgewise subdivision is the edgewise
realization map.** Read through the relabelling of each vertex `u` of the edgewise subdivision by
its edgewise point, the refinement homeomorphism of the geometric edgewise subdivision onto `|K|`
is the canonical edgewise realization map. -/
theorem coordinateRealizationHomeomorph_comp_realizationMap_imageComplexVertexEmbedding
    (hk : k ≠ 0)
    (hf : ((K.edgewiseSubdivision k).imageComplex _
      (injective_linearExtension_edgewisePoint K k)).faces.Finite) :
    (isSubdivision_imageComplex_edgewisePoint hk).coordinateRealizationHomeomorph hf ∘
        (SimplicialMap.ofMapLE _ map_imageComplexVertexEmbedding_le).realizationMap =
      edgewiseSubdivisionRealizationMap K k := by
  funext x
  refine Subtype.ext (DFunLike.coe_injective ?_)
  rw [comp_apply,
    Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply,
    realizationToAmbient_realizationMap_imageComplexVertexEmbedding,
    linearExtension_edgewisePoint_apply]

end Geometric

section Relative

variable {ι α : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex α}
  {f : α ↪ ι}

/-- Let `JL` be a geometric subdivision of the coordinate complex of `L` spanned by vertex data
`p` of a complex `L₀`, with refinement homeomorphism read on `|L₀|` equal to `π`. A copy of `JL`
in a subdivision `J` of the coordinate complex of `K`, along a vertex map `g₀`, is a copy of `L₀`
along `g₀ ∘ (v ↦ p v)`, with `π` in place of the refinement homeomorphism of `JL`. -/
private theorem exists_embedding_trans {γ : Type*} {L₀ : AbstractSimplicialComplex γ}
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    {p : γ → α → ℝ} {hp : Injective (L₀.linearExtension p)}
    (hJL : (L₀.imageComplex p hp).IsSubdivision
      (L.imageComplex _ (injective_linearExtension_single L)))
    (hJLf : (L₀.imageComplex p hp).faces.Finite) {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    {hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K))}
    {hJf : J.faces.Finite} {π : Realization L₀ → Realization L}
    (hπ : hJL.coordinateRealizationHomeomorph hJLf ∘
      (SimplicialMap.ofMapLE _ map_imageComplexVertexEmbedding_le).realizationMap = π)
    (h : ∃ (g₀ : (L₀.imageComplex p hp).vertices ↪ J.vertices)
      (hg₀ : (L₀.imageComplex p hp).vertexScheme.toPreAbstractSimplicialComplex.map g₀ ≤
        J.vertexScheme.toPreAbstractSimplicialComplex),
      hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g₀ hg₀).realizationMap =
          (SimplicialMap.ofMapLE f hL).realizationMap ∘ hJL.coordinateRealizationHomeomorph hJLf ∧
      (∀ v, v ∈ range g₀ ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
          range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
      ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g₀ →
        ρ ∈ (L₀.imageComplex p hp).vertexScheme.toPreAbstractSimplicialComplex.map g₀) :
    ∃ (g : γ ↪ J.vertices)
      (hg : L₀.toPreAbstractSimplicialComplex.map g ≤
        J.vertexScheme.toPreAbstractSimplicialComplex),
      hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
          (SimplicialMap.ofMapLE f hL).realizationMap ∘ π ∧
      (∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
          range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
      ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
        ρ ∈ L₀.toPreAbstractSimplicialComplex.map g := by
  obtain ⟨g₀, hg₀, hsq, hv, hface⟩ := h
  set q := imageComplexVertexEmbedding L₀ hp
  have hq : L₀.toPreAbstractSimplicialComplex.map q ≤ _ := map_imageComplexVertexEmbedding_le
  -- Relabelling along `q.trans g₀` is relabelling along `q` and then along `g₀`.
  set φ := (SimplicialMap.ofMapLE g₀ hg₀).comp (SimplicialMap.ofMapLE q hq)
  have hφ : ⇑φ = ⇑(q.trans g₀) := by
    rw [SimplicialMap.coe_comp, SimplicialMap.coe_ofMapLE, SimplicialMap.coe_ofMapLE,
      Embedding.coe_trans]
  have hg : L₀.toPreAbstractSimplicialComplex.map (q.trans g₀) ≤
      J.vertexScheme.toPreAbstractSimplicialComplex := by
    rw [← hφ]
    exact φ.map_le
  have hcomp : (SimplicialMap.ofMapLE (q.trans g₀) hg).realizationMap =
      (SimplicialMap.ofMapLE g₀ hg₀).realizationMap ∘
        (SimplicialMap.ofMapLE q hq).realizationMap := by
    rw [show SimplicialMap.ofMapLE (q.trans g₀) hg = φ from
      DFunLike.coe_injective (by rw [SimplicialMap.coe_ofMapLE, hφ]),
      SimplicialMap.realizationMap_comp, ContinuousMap.coe_comp]
  have hrange : range (q.trans g₀) = range g₀ := by
    rw [Embedding.coe_trans, imageComplexVertexEmbedding_surjective.range_comp]
  refine ⟨q.trans g₀, hg, ?_, fun v => ?_, fun ρ hρ hρg => ?_⟩
  · rw [hcomp, ← comp_assoc, hsq, comp_assoc, hπ]
  · rw [hrange, hv v]
  · obtain ⟨τ, hτ, rfl⟩ := hface ρ hρ (hrange ▸ hρg)
    obtain ⟨ρ', hρ', rfl⟩ := mem_vertexScheme_imageComplex_iff.mp hτ
    exact PreAbstractSimplicialComplex.mem_map_iff.mpr
      ⟨ρ', hρ', by rw [Embedding.coe_trans, ← Finset.image_image]⟩

variable [LinearOrder α] {k : ℕ}

/-- **Edgewise refinement over a subcomplex.** Let `L` be relabelled into a complex `K` on a
finite vertex type along an injective vertex map `f`, so that `|L|` is a subpolyhedron of `|K|`
through the relabelling map `j`, and let `k ≠ 0`. The `k`-th edgewise subdivision of `L` extends
to a finite subdivision `J` of the coordinate complex of `K`, in the following sense. There is an
injective map `g` from the vertices of the edgewise subdivision of `L` to those of `J`, relabelling
the edgewise subdivision into `J`, such that

* the refinement homeomorphism `e_J` of `J` satisfies `e_J ∘ g = j ∘ π`, where `π` is the
  edgewise realization map of `L`;
* the vertices of `J` in the image of `g` are those that `e_J` sends into the image of `j`;
* every face of `J` whose vertices are in the image of `g` is the image of a face of the edgewise
  subdivision of `L`.

So `J` refines `K` edgewise over `|L|`, with the part of `J` over `|L|` a copy of the edgewise
subdivision of `L`. -/
theorem exists_comp_realizationMap_edgewiseSubdivision_eq [Finite ι]
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    (hk : k ≠ 0) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (g : L.EdgewiseVertex k ↪ J.vertices)
      (hg : (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map g ≤
        J.vertexScheme.toPreAbstractSimplicialComplex),
      hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
          (SimplicialMap.ofMapLE f hL).realizationMap ∘ edgewiseSubdivisionRealizationMap L k ∧
      (∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
          range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
      ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
        ρ ∈ (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map g := by
  have : Finite α := Finite.of_injective f f.injective
  have hJL := isSubdivision_imageComplex_edgewisePoint (K := L) hk
  have hJLf : ((L.edgewiseSubdivision k).imageComplex _
      (injective_linearExtension_edgewisePoint L k)).faces.Finite :=
    finite_faces_imageComplex_iff.2 (toFinite _)
  obtain ⟨J, hJ, hJf, h⟩ := hJL.exists_comp_realizationMap_ofMapLE_eq hL hJLf
  exact ⟨J, hJ, hJf, exists_embedding_trans hL hJL hJLf
    (coordinateRealizationHomeomorph_comp_realizationMap_imageComplexVertexEmbedding hk hJLf) h⟩

/-- **Edgewise refinement over a subcomplex, keeping a disjoint subcomplex.** Let `L` and `L'` be
relabelled into a complex `K` on a finite vertex type along injective vertex maps `f` and `f'` with
disjoint ranges, for instance two subcomplexes with no common vertex, and let `k ≠ 0`. Then `K` has
a finite geometric refinement `J` which is the `k`-th edgewise subdivision over `|L|`, as in
`AbstractSimplicialComplex.exists_comp_realizationMap_edgewiseSubdivision_eq`, and does not change
`L'`: there is an injective map `g'` from the vertices of `L'` to those of `J`, relabelling `L'`
into `J`, such that

* the refinement homeomorphism `e_J` of `J` satisfies `e_J ∘ g' = j'`, the relabelling map of
  `L'`;
* the vertices of `J` in the image of `g'` are those that `e_J` sends into the image of `j'`;
* every face of `J` whose vertices are in the image of `g'` is the image of a face of `L'`.

This is the subdivision of an embedded complex made in one chart step of the construction of a
smooth triangulation of a non-compact manifold: edgewise near the chart, where the complex is
rectified, and unchanged away from it, so that the complex stabilizes near every point. -/
theorem exists_comp_realizationMap_edgewiseSubdivision_eq_of_disjoint [Finite ι] {β : Type*}
    {L' : AbstractSimplicialComplex β} {f' : β ↪ ι}
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    (hL' : L'.toPreAbstractSimplicialComplex.map f' ≤ K.toPreAbstractSimplicialComplex)
    (hff' : Disjoint (range f) (range f')) (hk : k ≠ 0) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite),
      (∃ (g : L.EdgewiseVertex k ↪ J.vertices)
        (hg : (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map g ≤
          J.vertexScheme.toPreAbstractSimplicialComplex),
        hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
            (SimplicialMap.ofMapLE f hL).realizationMap ∘ edgewiseSubdivisionRealizationMap L k ∧
        (∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
            range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
        ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
          ρ ∈ (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map g) ∧
      ∃ (g' : β ↪ J.vertices)
        (hg' : L'.toPreAbstractSimplicialComplex.map g' ≤
          J.vertexScheme.toPreAbstractSimplicialComplex),
        hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g' hg').realizationMap =
            (SimplicialMap.ofMapLE f' hL').realizationMap ∧
        (∀ v, v ∈ range g' ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
            range (SimplicialMap.ofMapLE f' hL').realizationMap) ∧
        ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g' →
          ρ ∈ L'.toPreAbstractSimplicialComplex.map g' := by
  have : Finite α := Finite.of_injective f f.injective
  have : Finite β := Finite.of_injective f' f'.injective
  have hJL := isSubdivision_imageComplex_edgewisePoint (K := L) hk
  have hJLf : ((L.edgewiseSubdivision k).imageComplex _
      (injective_linearExtension_edgewisePoint L k)).faces.Finite :=
    finite_faces_imageComplex_iff.2 (toFinite _)
  have hJL'f : (L'.imageComplex _ (injective_linearExtension_single L')).faces.Finite :=
    finite_faces_imageComplex_iff.2 (toFinite _)
  have hJL' := Geometry.SimplicialComplex.IsSubdivision.refl
    (L'.imageComplex _ (injective_linearExtension_single L'))
  obtain ⟨J, hJ, hJf, h, h'⟩ :=
    hJL.exists_comp_realizationMap_ofMapLE_eq_of_disjoint hL hJLf hL' hff' hJL' hJL'f
  -- The refinement homeomorphism of the coordinate complex of `L'` onto itself, read on `|L'|`,
  -- is the identity.
  have hid : hJL'.coordinateRealizationHomeomorph hJL'f ∘
      (SimplicialMap.ofMapLE _ map_imageComplexVertexEmbedding_le).realizationMap = id := by
    funext x
    refine Subtype.ext (DFunLike.coe_injective ?_)
    rw [comp_apply,
      Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply,
      realizationToAmbient_realizationMap_imageComplexVertexEmbedding,
      linearExtension_single_apply, id]
  obtain ⟨g', hg', hsq', hv', hface'⟩ := exists_embedding_trans hL' hJL' hJL'f hid h'
  exact ⟨J, hJ, hJf, exists_embedding_trans hL hJL hJLf
    (coordinateRealizationHomeomorph_comp_realizationMap_imageComplexVertexEmbedding hk hJLf) h,
    g', hg', hsq'.trans (comp_id _), hv', hface'⟩

/-- **Injectivity of a relabelling with an edgewise copy.** Let `L` be relabelled into `K` along
a vertex map `fL`, with realization map `j`, and let the `k`-th edgewise subdivision of `L`,
`k ≠ 0`, be relabelled into a complex `K'` along an injective vertex map, with realization map `ψ`.
If `π ∘ ψ = j ∘ π_L` for an injective map `π : |K'| → |K|`, where `π_L` is the edgewise realization
map of `L`, then `fL` is injective. -/
theorem injective_of_comp_realizationMap_edgewiseSubdivision_eq [DecidableEq ι] {fL : α → ι}
    {hL : L.toPreAbstractSimplicialComplex.map fL ≤ K.toPreAbstractSimplicialComplex}
    (hk : k ≠ 0) {κ : Type*} [DecidableEq κ] {K' : AbstractSimplicialComplex κ}
    {π : Realization K' → Realization K} {q : L.EdgewiseVertex k ↪ κ}
    {hq : (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map q ≤
      K'.toPreAbstractSimplicialComplex} (hπi : Injective π)
    (hπψ : ∀ y, π ((SimplicialMap.ofMapLE q hq).realizationMap y) =
      (SimplicialMap.ofMapLE fL hL).realizationMap (edgewiseSubdivisionRealizationMap L k y)) :
    Injective fL := by
  -- The realization map of `fL` is injective, since `π_L` is onto.
  rw [← SimplicialMap.coe_ofMapLE fL hL, ← SimplicialMap.realizationMap_injective_iff]
  refine Injective.of_comp_right (fun y y' hyy' =>
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_ofMapLE_injective
      q.injective hq (hπi ?_)) (edgewiseSubdivisionRealizationMap_surjective hk)
  rw [hπψ, hπψ]
  exact hyy'

end Relative

end AbstractSimplicialComplex
