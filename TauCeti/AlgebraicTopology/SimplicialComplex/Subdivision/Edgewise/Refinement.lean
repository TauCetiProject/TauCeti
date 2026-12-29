/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex.VertexScheme
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Refinement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Realization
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
`AbstractSimplicialComplex.coordinateRealizationHomeomorph_comp_imageComplexVertexEmbedding`).

Combined with the relative subdivision theorem
`Geometry.SimplicialComplex.IsSubdivision.exists_comp_realizationMap_ofMapLE_eq`, this subdivides a
complex edgewise over a subcomplex only. Let `L` be relabelled into a complex `K` on a finite
vertex type along an injective vertex map, for instance a subcomplex. Then the `k`-th edgewise
subdivision of `L` extends to a finite subdivision `J` of the coordinate complex of `K`: the
vertices of the edgewise subdivision of `L` relabel into those of `J`, compatibly with the
refinement homeomorphism of `J`, the edgewise realization map of `L` and the relabelling of `L`,
and the faces of `J` over `|L|` are exactly the relabelled faces of the edgewise subdivision of `L`
(`AbstractSimplicialComplex.exists_comp_realizationMap_edgewiseSubdivision_eq`). Outside `|L|`
the refinement `J` is arbitrary.

In the construction of a smooth triangulation of a non-compact manifold
(Munkres, *Elementary Differential Topology*, proof of Theorem 10.6), each chart step must change
the embedded complex only near the new chart, so that the complex stabilizes near every point. The
perturbations of a chart step are made on fine edgewise subdivisions; this file provides the
subdivision of the whole complex which is edgewise exactly over the part of the complex near the
chart.

## Main results

* `AbstractSimplicialComplex.injective_linearExtension_edgewisePoint`: the edgewise points of the
  vertices of the edgewise subdivision have injective linear extension, so they span a geometric
  complex in the coordinate space.
* `AbstractSimplicialComplex.isSubdivision_imageComplex_edgewisePoint`: for `k ≠ 0` that geometric
  complex subdivides the coordinate complex of `K`.
* `AbstractSimplicialComplex.coordinateRealizationHomeomorph_comp_imageComplexVertexEmbedding`: its
  refinement homeomorphism is the edgewise realization map.
* `AbstractSimplicialComplex.exists_comp_realizationMap_edgewiseSubdivision_eq`: the edgewise
  subdivision of a relabelled subcomplex extends to a finite subdivision of the coordinate complex
  of the whole complex.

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
`ι → ℝ`, have injective linear extension over the realization of the subdivision, since the
edgewise realization map is injective. -/
theorem injective_linearExtension_edgewisePoint :
    Injective ((K.edgewiseSubdivision k).linearExtension
      fun u => (edgewisePoint u.val : ι → ℝ)) := by
  intro x y hxy
  rw [linearExtension_edgewisePoint_apply, linearExtension_edgewisePoint_apply] at hxy
  exact edgewiseSubdivisionRealizationMap_injective (Subtype.ext (DFunLike.coe_injective hxy))

/-- **The edgewise subdivision is a geometric subdivision.** For `k ≠ 0`, the geometric complex
in `ι → ℝ` spanned by the edgewise points of the vertices of the `k`-th edgewise subdivision of
`K` subdivides the coordinate complex of `K`: it has the same polyhedron, and each of its simplices
lies in the closed simplex on the face of `K` spanned by the entries of its vertices. -/
theorem isSubdivision_imageComplex_edgewisePoint (hk : k ≠ 0) :
    ((K.edgewiseSubdivision k).imageComplex _
        (injective_linearExtension_edgewisePoint K k)).IsSubdivision
      (K.imageComplex _ (injective_linearExtension_single K)) where
  space_eq := by
    rw [space_imageComplex, space_imageComplex]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨edgewiseSubdivisionRealizationMap K k x, by
        rw [linearExtension_single_apply, linearExtension_edgewisePoint_apply]⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := edgewiseSubdivisionRealizationMap_surjective (K := K) hk y
      exact ⟨x, by rw [linearExtension_single_apply, linearExtension_edgewisePoint_apply]⟩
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
    have hmem := edgewisePoint_mem_convexHull hk (u := u.val)
      (σ := ρ.biUnion fun u => Finset.univ.image u.val) fun l =>
      Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
    have himage := mem_image_of_mem (Finsupp.lcoeFun (α := ι) (M := ℝ) (R := ℝ)) hmem
    rw [LinearMap.image_convexHull, image_image] at himage
    -- The coordinate functions of the vertices `Finsupp.single v 1` are `Pi.single v 1`; the two
    -- images of entries differ only in their decidable equality instances.
    convert himage using 6
    · exact (Finsupp.coe_single _ _).symm
    · ext
      simp
    · exact (Finsupp.lcoeFun_apply _).symm

/-- **The refinement homeomorphism of the geometric edgewise subdivision is the edgewise
realization map.** Read through the relabelling of each vertex `u` of the edgewise subdivision by
its edgewise point, the refinement homeomorphism of the geometric edgewise subdivision onto `|K|`
is the canonical edgewise realization map. -/
theorem coordinateRealizationHomeomorph_comp_imageComplexVertexEmbedding (hk : k ≠ 0)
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

variable {ι α : Type*} [LinearOrder α] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex α} {f : α ↪ ι} {k : ℕ}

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
  set q := imageComplexVertexEmbedding (L.edgewiseSubdivision k)
    (injective_linearExtension_edgewisePoint L k)
  have hq : (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map q ≤ _ :=
    map_imageComplexVertexEmbedding_le
  have hJLf : ((L.edgewiseSubdivision k).imageComplex _
      (injective_linearExtension_edgewisePoint L k)).faces.Finite :=
    finite_faces_imageComplex_iff.2 (toFinite _)
  obtain ⟨J, hJ, hJf, g₀, hg₀, hsq, hv, hface⟩ :=
    hJL.exists_comp_realizationMap_ofMapLE_eq hL hJLf
  have hg : (L.edgewiseSubdivision k).toPreAbstractSimplicialComplex.map (q.trans g₀) ≤
      J.vertexScheme.toPreAbstractSimplicialComplex := by
    intro τ hτ
    obtain ⟨ρ, hρ, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hτ
    rw [Embedding.coe_trans, ← Finset.image_image]
    exact hg₀ (PreAbstractSimplicialComplex.mem_map_iff.mpr
      ⟨_, hq (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨ρ, hρ, rfl⟩), rfl⟩)
  -- Relabelling along `q.trans g₀` is relabelling along `q` and then along `g₀`.
  have hcomp : (SimplicialMap.ofMapLE (q.trans g₀) hg).realizationMap =
      (SimplicialMap.ofMapLE g₀ hg₀).realizationMap ∘
        (SimplicialMap.ofMapLE q hq).realizationMap := by
    funext x
    refine Subtype.ext ?_
    simp only [comp_apply, SimplicialMap.realizationMap_val, SimplicialMap.coe_ofMapLE,
      Embedding.coe_trans]
    exact Finsupp.mapDomain_comp
  have hrange : range (q.trans g₀) = range g₀ := by
    rw [Embedding.coe_trans, surjective_imageComplexVertexEmbedding.range_comp]
  refine ⟨J, hJ, hJf, q.trans g₀, hg, ?_, fun v => ?_, fun ρ hρ hρg => ?_⟩
  · rw [hcomp, ← comp_assoc, hsq, comp_assoc,
      coordinateRealizationHomeomorph_comp_imageComplexVertexEmbedding hk]
  · rw [hrange, hv v]
  · obtain ⟨τ, hτ, rfl⟩ := hface ρ hρ (hrange ▸ hρg)
    obtain ⟨ρ', hρ', rfl⟩ := mem_vertexScheme_imageComplex_iff.mp hτ
    exact PreAbstractSimplicialComplex.mem_map_iff.mpr
      ⟨ρ', hρ', by rw [Embedding.coe_trans, ← Finset.image_image]⟩

end Relative

end AbstractSimplicialComplex
