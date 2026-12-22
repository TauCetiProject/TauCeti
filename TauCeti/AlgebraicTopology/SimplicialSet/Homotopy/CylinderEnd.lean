/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Simplices at the ends of a cylinder

Membership of simplices of the cylinder `X ⊗ Δ[1]` in its final end. Simplices of the initial
end never lie in the final end, a pointwise form of `SSet.range_ι₀_inf_range_ι₁`. A map of
cylinders induced by a map `X ⟶ X'` both preserves and reflects membership in the final end.

## Main results

* `SSet.ι₀_app_notMem_range_ι₁_app`: the initial end does not meet the final end.
* `SSet.whiskerRight_app_mem_range_ι₁_iff`: a simplex is at the final end exactly when its image
  under `a ▷ Δ[1]` is.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

namespace SSet

variable {X X' : SSet.{u}}

/-- A simplex at the initial end of a cylinder is not at the final end. -/
lemma ι₀_app_notMem_range_ι₁_app {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    (ι₀ : X ⟶ X ⊗ Δ[1]).app n x ∉ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n) := by
  intro h
  have h' : (ι₀ : X ⟶ X ⊗ Δ[1]).app n x ∈
      ((Subcomplex.range (ι₀ : X ⟶ X ⊗ Δ[1])) ⊓ Subcomplex.range ι₁).obj n :=
    ⟨⟨x, rfl⟩, h⟩
  simp only [range_ι₀_inf_range_ι₁, Subfunctor.bot_obj, Set.mem_empty_iff_false] at h'

/-- A simplex is at the final end of a cylinder exactly when its image under the cylinder
map induced by `a` is at the final end. -/
lemma whiskerRight_app_mem_range_ι₁_iff (a : X ⟶ X') {n : SimplexCategoryᵒᵖ}
    (x : (X ⊗ Δ[1]).obj n) :
    (a ▷ Δ[1]).app n x ∈ Set.range ((ι₁ : X' ⟶ X' ⊗ Δ[1]).app n) ↔
      x ∈ Set.range ((ι₁ : X ⟶ X ⊗ Δ[1]).app n) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨x.1, Prod.ext (by simp) ?_⟩
    obtain ⟨⟨m⟩⟩ := n
    ext k
    simpa using congrArg (fun z : (X' ⊗ Δ[1]) _⦋m⦌ ↦ (z.2 k : ℕ)) hy
  · rintro ⟨y, rfl⟩
    exact ⟨a.app n y, (congr($(ι₁_comp a).app n y)).symm⟩

end SSet
