/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spanning images by joint eigenvectors of individual blocks

Suppose joint eigenvectors span a source space and the operators defining its blocks preserve
those eigenvectors' joint eigenspaces. Then the image of the sum of the blocks under a linear
map is spanned by images of eigenvectors belonging to individual source blocks. If the map
sends each block into a specified target submodule, each generator carries that target membership
with the same label. Neither the source blocks nor their images have to be disjoint.

The application to Hecke eigenforms is `New.Data.range_goodLift_le` in
`grh/src/New/Determinant/Chain/NormOfChain.lean` of [grh-lean][short-proof] at `72fead1`.

[short-proof]: https://github.com/lsernau/grh-lean
-/

public section

open Module

namespace LinearMap

/-- The image of a sum of block-operator ranges is spanned by images of nonzero joint eigenvectors
from individual blocks, with membership in the corresponding target submodule. The source
operators `P b` need only commute with the operators `A i`; idempotence is not required. -/
theorem map_iSup_range_eq_span_jointEigenvectors {K V W ι β : Type*}
    [CommRing K] [AddCommGroup V] [Module K V] [AddCommMonoid W] [Module K W]
    (L : V →ₗ[K] W) (A : ι → End K V) (P : β → End K V) (Q : β → Submodule K W)
    (hspan : (⨆ χ : ι → K, ⨅ i, (A i).eigenspace (χ i)) = ⊤)
    (hP : ∀ b i, Commute (P b) (A i)) (hL : ∀ b, (range (P b)).map L ≤ Q b) :
    (⨆ b, range (P b)).map L = Submodule.span K
      {y | ∃ b x, x ∈ range (P b) ∧ x ≠ 0 ∧
        (∃ χ : ι → K, ∀ i, A i x = χ i • x) ∧ L x = y ∧ y ∈ Q b} := by
  -- Map the spanning decomposition through each block operator before applying `L`.
  have hblock (b : β) :
      range (P b) = ⨆ χ : ι → K, (⨅ i, (A i).eigenspace (χ i)).map (P b) := by
    rw [← Submodule.map_iSup, hspan, Submodule.map_top]
  rw [Submodule.map_iSup]
  refine le_antisymm (iSup_le fun b ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [hblock b, Submodule.map_iSup]
    refine iSup_le fun χ y hy ↦ ?_
    obtain ⟨x, ⟨z, hz, rfl⟩, rfl⟩ := hy
    by_cases hx : P b z = 0
    · simp [hx]
    have hr : P b z ∈ range (P b) := mem_range_self _ _
    refine Submodule.subset_span ⟨b, P b z, hr, hx, ⟨χ, fun i ↦ ?_⟩, rfl, hL b ⟨_, hr, rfl⟩⟩
    have hzi := End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hz i)
    calc
      A i (P b z) = P b (A i z) := (LinearMap.congr_fun (hP b i).eq z).symm
      _ = χ i • P b z := by rw [hzi, map_smul]
  · rintro _ ⟨b, x, hx, _, _, rfl, _⟩
    exact Submodule.mem_iSup_of_mem b ⟨x, hx, rfl⟩

end LinearMap
