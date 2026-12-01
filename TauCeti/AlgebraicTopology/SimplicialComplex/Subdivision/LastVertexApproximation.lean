/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# The last-vertex map approximates the subdivision homeomorphism

Let `K` be a simplicial complex with linearly ordered vertices and `sd K` its barycentric
subdivision, with its vertices, the faces of `K`, ordered by a linear extension of inclusion
(`AbstractSimplicialComplex.orderedBarycentricSubdivision`). The canonical homeomorphism
`b : |sd K| ≃ₜ |K|` (`AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`)
sends the vertex standing for a face to the barycenter of that face and is affine on each simplex
of `sd K` (`AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph_apply`).

The last-vertex map `λ : sd K → K` is a simplicial approximation of `b`
(`AbstractSimplicialComplex.isSimplicialApproximation_lastVertexMap`): a point of `|sd K|` whose
support is a chain of faces `τ₁ ⊂ ⋯ ⊂ τₖ` is sent by `b` to a point with support the largest face
`τₖ`, and the last-vertex map sends every `τᵢ` to a vertex of `τₖ`.

## Main definitions

* `AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`: the canonical
  homeomorphism `|sd K| ≃ₜ |K|`, on the barycentric subdivision with ordered vertices.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 2.C, proof of
  Theorem 2C.3, pp. 179–180.
* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley 1984, §17.
-/

public section

noncomputable section

universe u

namespace AbstractSimplicialComplex

variable {α : Type u} [LinearOrder α] (K : AbstractSimplicialComplex α)

/-- The ordered barycentric subdivision has the same faces as the barycentric subdivision: the
simplicial isomorphism sending a vertex to the face of `K` it stands for. -/
private def orderedBarycentricSubdivisionRelabel :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex where
  toFun := ofSubdivisionVertex K
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex, mem_orderedBarycentricSubdivision_iff] at hs
    refine TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.2
      ⟨hs.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simpa only [subdivisionFace_def] using hs.2 p hp q hq

private theorem orderedBarycentricSubdivisionRelabel_apply
    (p : LinearExtension (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)) :
    orderedBarycentricSubdivisionRelabel K p = ofSubdivisionVertex K p :=
  (rfl)

/-- The inverse of `orderedBarycentricSubdivisionRelabel`: a face of `K`, as a vertex of the
ordered barycentric subdivision. -/
private def orderedBarycentricSubdivisionRelabelInv :
    PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex where
  toFun := toLinearExtension
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hs
    refine (mem_orderedBarycentricSubdivision_iff K).2 ⟨hs.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
    simpa only [subdivisionFace_toLinearExtension] using hs.2 σ hσ τ hτ

open Classical in
/-- The canonical homeomorphism `|sd K| ≃ₜ |K|`, on the barycentric subdivision with its vertices
ordered by a linear extension of inclusion
(`AbstractSimplicialComplex.orderedBarycentricSubdivision`).
The two subdivisions have the same faces and differ only in the order of their vertices, so their
realizations are identified, and this is followed by
`AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph`, which sends the vertex
standing for a face to the barycenter of that face. -/
def orderedBarycentricSubdivisionRealizationHomeomorph :
    Realization (orderedBarycentricSubdivision K) ≃ₜ Realization K :=
  ((orderedBarycentricSubdivisionRelabel K).realizationHomeomorph
    (orderedBarycentricSubdivisionRelabelInv K)
    (DFunLike.ext _ _ fun p ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact toLinearExtension_ofSubdivisionVertex K p)
    (DFunLike.ext _ _ fun τ ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact ofSubdivisionVertex_toLinearExtension K τ)).trans
    (barycentricSubdivisionRealizationHomeomorph K)

/-- The coordinates of the image of a point `x` of `|sd K|` under the canonical homeomorphism
`|sd K| ≃ₜ |K|`: the combination, with the weights of `x`, of the barycenters of the faces of `K`
carrying positive weight in `x`. -/
theorem orderedBarycentricSubdivisionRealizationHomeomorph_apply
    (x : Realization (orderedBarycentricSubdivision K)) :
    (orderedBarycentricSubdivisionRealizationHomeomorph K x : α →₀ ℝ) =
      ∑ p ∈ x.val.support, x.val p • faceBarycenter K (ofSubdivisionVertex K p) := by
  classical
  simp only [orderedBarycentricSubdivisionRealizationHomeomorph, Homeomorph.trans_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    barycentricSubdivisionLinearMap_eq_linearCombination]
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Function.comp_apply, orderedBarycentricSubdivisionRelabel_apply]

/-- The canonical homeomorphism `|sd K| ≃ₜ |K|` sends the vertex of `sd K` standing for a face of
`K` to the barycenter of that face. -/
theorem orderedBarycentricSubdivisionRealizationHomeomorph_vertex
    (p : LinearExtension (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)) :
    (orderedBarycentricSubdivisionRealizationHomeomorph K
        (vertex (orderedBarycentricSubdivision K) p) : α →₀ ℝ) =
      faceBarycenter K (ofSubdivisionVertex K p) := by
  classical
  simp [orderedBarycentricSubdivisionRealizationHomeomorph_apply, vertex_val]

/-- The inverse of the canonical homeomorphism `|sd K| ≃ₜ |K|` sends the barycenter of a face of
`K` to the vertex of `sd K` standing for that face. -/
theorem orderedBarycentricSubdivisionRealizationHomeomorph_symm_apply_eq_vertex
    {y : Realization K} {σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex}
    (hy : (y : α →₀ ℝ) = faceBarycenter K σ) :
    (orderedBarycentricSubdivisionRealizationHomeomorph K).symm y =
      vertex (orderedBarycentricSubdivision K) (toLinearExtension σ) := by
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext (by simp only [orderedBarycentricSubdivisionRealizationHomeomorph_vertex,
    ofSubdivisionVertex_toLinearExtension, hy])

/-- A vertex `v` of `K` carries positive weight in the image in `|K|` of a point `x` of `|sd K|`
exactly when it lies in one of the faces of `K` carrying positive weight in `x`. -/
theorem mem_support_orderedBarycentricSubdivisionRealizationHomeomorph
    (x : Realization (orderedBarycentricSubdivision K)) {v : α} :
    v ∈ (orderedBarycentricSubdivisionRealizationHomeomorph K x : α →₀ ℝ).support ↔
      ∃ p ∈ x.val.support, v ∈ subdivisionFace K p := by
  classical
  simp only [orderedBarycentricSubdivisionRealizationHomeomorph, Homeomorph.trans_apply,
    barycentricSubdivisionRealizationHomeomorph_apply,
    mem_support_barycentricSubdivisionRealizationMap,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    Finset.exists_mem_image, orderedBarycentricSubdivisionRelabel_apply, subdivisionFace_def]

/-- **The last-vertex map is a simplicial approximation of the subdivision homeomorphism.** A point
of `|sd K|` in the open simplex of a chain of faces `τ₁ ⊂ ⋯ ⊂ τₖ` of `K` is sent by
`b : |sd K| ≃ₜ |K|` into the open simplex of `τₖ`, and the last-vertex map sends every `τᵢ` to a
vertex of `τₖ`. -/
theorem isSimplicialApproximation_lastVertexMap :
    (lastVertexMap K).IsSimplicialApproximation
      (orderedBarycentricSubdivisionRealizationHomeomorph K) := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.isSimplicialApproximation_iff]
  rintro x _ hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
  exact (mem_support_orderedBarycentricSubdivisionRealizationHomeomorph K x).2
    ⟨p, hp, by rw [lastVertexMap_apply]; exact Finset.max'_mem _ _⟩

end AbstractSimplicialComplex
