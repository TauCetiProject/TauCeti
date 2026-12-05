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
`b : |sd K| ≃ₜ |K|` (`AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`,
in `TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph`) sends the vertex standing
for a face to the barycenter of that face and is affine on each simplex of `sd K`
(`AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph_apply`).

The last-vertex map `λ : sd K → K` is a simplicial approximation of `b`
(`AbstractSimplicialComplex.isSimplicialApproximation_lastVertexMap`): a point of `|sd K|` whose
support is a chain of faces `τ₁ ⊂ ⋯ ⊂ τₖ` is sent by `b` to a point with support the largest face
`τₖ`, and the last-vertex map sends every `τᵢ` to a vertex of `τₖ`.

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
