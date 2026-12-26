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

/-- Every edge lies on the boundary of the solid triangle. -/
theorem edge_mem_manifoldBoundary {σ : Finset (Fin 3)} (hcard : σ.card = 2) :
    σ ∈ manifoldBoundary (simplex Finset.univ) := by
  rw [manifoldBoundary_simplex, mem_simplexBoundary]
  refine ⟨Finset.card_pos.mp (by omega), Finset.ssubset_univ_iff.mpr ?_⟩
  intro h
  rw [h, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Every set of vertices of the solid triangle lies in exactly one triangle. -/
theorem ncard_triangles_containing {σ : Finset (Fin 3)} :
    {τ | τ ∈ simplex Finset.univ ∧ σ ⊆ τ ∧ τ.card = 2 + 1}.ncard = 1 := by
  have hfaces : {τ | τ ∈ simplex Finset.univ ∧ σ ⊆ τ ∧ τ.card = 2 + 1} =
      ({Finset.univ} : Set (Finset (Fin 3))) := by
    ext τ
    constructor
    · rintro ⟨-, -, hτ⟩
      exact Set.mem_singleton_iff.mpr (Finset.eq_univ_of_card τ (by simpa using hτ))
    · rintro rfl
      exact ⟨self_mem_simplex.mpr (by simp), Finset.subset_univ σ, by simp⟩
  rw [hfaces, Set.ncard_singleton]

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
