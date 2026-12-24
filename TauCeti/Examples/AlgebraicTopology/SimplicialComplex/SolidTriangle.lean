/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Ridge

/-!
# The solid triangle as a combinatorial surface with boundary

The standard `2`-simplex on `Fin 3` is a combinatorial `2`-manifold
(`PreAbstractSimplicialComplex.isCombinatorialManifold_simplex`) whose boundary is the boundary of
the simplex (`PreAbstractSimplicialComplex.manifoldBoundary_simplex`), in particular nonvoid. Each
of its three edges lies on the boundary and in exactly one triangle, and the incidence count reads
`2 · 3 = 3 · 1 + 3`.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.SolidTriangle

/-- The solid triangle is a combinatorial `2`-manifold. -/
theorem isCombinatorialManifold :
    IsCombinatorialManifold (simplex (Finset.univ : Finset (Fin 3))) 2 :=
  isCombinatorialManifold_simplex (by simp)

/-- The edge `{0, 1}` lies on the boundary of the solid triangle. -/
theorem edge_mem_manifoldBoundary :
    ({0, 1} : Finset (Fin 3)) ∈ manifoldBoundary (simplex Finset.univ) := by
  rw [manifoldBoundary_simplex, mem_simplexBoundary]
  refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩⟩
  intro h
  have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h ▸ Finset.mem_univ 2
  simp at this

/-- Every edge of the solid triangle lies in exactly one triangle. -/
theorem ncard_triangles_containing_edge {σ : Finset (Fin 3)} (hcard : σ.card = 2) :
    {τ | τ ∈ simplex Finset.univ ∧ σ ⊆ τ ∧ τ.card = 2 + 1}.ncard = 1 := by
  refine isCombinatorialManifold.ncard_cofaces_eq_one hcard ?_
  rw [manifoldBoundary_simplex, mem_simplexBoundary]
  refine ⟨Finset.card_pos.mp (by omega),
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => ?_⟩⟩
  rw [h, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- The incidence count of the solid triangle: twice its edges are three times its triangles plus
its boundary edges. -/
theorem two_mul_ncard_edges :
    2 * {σ | σ ∈ simplex (Finset.univ : Finset (Fin 3)) ∧ σ.card = 2}.ncard =
      3 * {τ | τ ∈ simplex (Finset.univ : Finset (Fin 3)) ∧ τ.card = 3}.ncard +
        {σ | σ ∈ simplexBoundary (Finset.univ : Finset (Fin 3)) ∧ σ.card = 2}.ncard := by
  have h := isCombinatorialManifold.two_mul_ncard_eq_mul_ncard_add_ncard_manifoldBoundary two_pos
    (Set.toFinite _)
  rwa [manifoldBoundary_simplex] at h

end TauCeti.SolidTriangle
