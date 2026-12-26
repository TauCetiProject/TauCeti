/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Mesh

/-!
# Refinements of simplicial meshes

A simplicial mesh `M'` refines a mesh `M` if the two meshes cover the same region and every closed
cell of `M'` lies in a closed cell of `M`. Refinement is reflexive and transitive, and the mesh
size does not increase under it. The conforming Lagrange spaces of a fixed degree on a mesh are
contained in those on a refinement; nested meshes are the setting of multigrid methods.

## Main definitions

* `TauCeti.SimplicialMesh.IsRefinement`: `M'.IsRefinement M` states that `M'` refines `M`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 6.1, pp. 155–156.
-/

public section

open Set

namespace TauCeti.SimplicialMesh

variable {d : ℕ} {M M' M'' : SimplicialMesh d}

/-- The mesh `M'` refines the mesh `M`: the two meshes cover the same region, and every closed
cell of `M'` lies in a closed cell of `M`. -/
structure IsRefinement (M' M : SimplicialMesh d) : Prop where
  /-- The refinement covers the same region. -/
  domain_eq : M'.domain = M.domain
  /-- Every closed cell of the refinement lies in a closed cell of the coarser mesh. -/
  exists_closedInterior_subset : ∀ i, ∃ j, (M'.cell i).closedInterior ⊆ (M.cell j).closedInterior

/-- Every mesh refines itself. -/
@[refl]
theorem IsRefinement.refl (M : SimplicialMesh d) : M.IsRefinement M :=
  ⟨rfl, fun i ↦ ⟨i, subset_rfl⟩⟩

/-- A refinement of a refinement is a refinement. -/
@[trans]
theorem IsRefinement.trans (h' : M''.IsRefinement M') (h : M'.IsRefinement M) :
    M''.IsRefinement M where
  domain_eq := h'.domain_eq.trans h.domain_eq
  exists_closedInterior_subset i := by
    obtain ⟨j, hj⟩ := h'.exists_closedInterior_subset i
    obtain ⟨l, hl⟩ := h.exists_closedInterior_subset j
    exact ⟨l, hj.trans hl⟩

instance : IsTrans (SimplicialMesh d) IsRefinement :=
  ⟨fun _ _ _ ↦ IsRefinement.trans⟩

/-- A refinement has the same open domain. -/
theorem IsRefinement.domainOpens_eq (h : M'.IsRefinement M) : M'.domainOpens = M.domainOpens :=
  TopologicalSpace.Opens.ext <| by rw [coe_domainOpens, coe_domainOpens, h.domain_eq]

/-- The mesh size does not increase under refinement. -/
theorem IsRefinement.meshSize_le (h : M'.IsRefinement M) : M'.meshSize ≤ M.meshSize := by
  refine M'.meshSize_le M.meshSize_nonneg fun i ↦ ?_
  obtain ⟨j, hj⟩ := h.exists_closedInterior_subset i
  exact (Metric.diam_mono hj (M.cell j).isCompact_closedInterior.isBounded).trans
    (M.diam_le_meshSize j)

end TauCeti.SimplicialMesh
