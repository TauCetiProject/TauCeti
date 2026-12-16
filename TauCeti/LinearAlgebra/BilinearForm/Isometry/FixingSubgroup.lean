/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Pointwise stabilizers and orthogonal complements

An isometry in the pointwise stabilizer of a set fixes each of its elements,
even for a sesquilinear form with values in another module.
For a bilinear form, fixing a submodule pointwise preserves its orthogonal complement.
Applying this to the complement itself gives a criterion for preserving the original submodule.
-/

public section

namespace LinearMap

/-- An isometry in the pointwise stabilizer of a set fixes each vector in that set. -/
theorem apply_eq_of_mem_fixingSubgroup {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {σ τ : R →+* R} (B : M →ₛₗ[σ] M →ₛₗ[τ] N) {s : Set M} {g : B.isometryGroup} {x : M}
    (hg : g ∈ fixingSubgroup B.isometryGroup s) (hx : x ∈ s) :
    (g : M ≃ₗ[R] M) x = x := by
  simpa only [isometryGroup_smul_apply] using (mem_fixingSubgroup_iff _).mp hg x hx

end LinearMap

namespace LinearMap.BilinForm

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (B : LinearMap.BilinForm R M) {W : Submodule R M} {g : B.isometryGroup} {x : M}

/-- An isometry fixing `W` pointwise preserves its orthogonal complement. -/
theorem apply_mem_orthogonal_of_mem_fixingSubgroup
    (hg : g ∈ fixingSubgroup B.isometryGroup (W : Set M)) (hx : x ∈ B.orthogonal W) :
    (g : M ≃ₗ[R] M) x ∈ B.orthogonal W := by
  refine mem_orthogonal_iff.mpr fun y hy ↦ ?_
  have hgy := B.apply_eq_of_mem_fixingSubgroup hg hy
  rw [← hgy, LinearMap.isometryGroup_map_app]
  exact mem_orthogonal_iff.mp hx y hy

/-- If `W` and its orthogonal complement span the ambient module of a reflexive,
right-separating form, fixing the complement pointwise preserves `W`. -/
theorem apply_mem_of_mem_fixingSubgroup_orthogonal_of_sup_eq_top
    (hB : B.IsRefl) (hsep : B.SeparatingRight) (hW : W ⊔ B.orthogonal W = ⊤)
    (hg : g ∈ fixingSubgroup B.isometryGroup (B.orthogonal W : Set M)) (hx : x ∈ W) :
    (g : M ≃ₗ[R] M) x ∈ W := by
  rw [← B.orthogonal_orthogonal_of_sup_eq_top hB hsep W hW]
  exact B.apply_mem_orthogonal_of_mem_fixingSubgroup hg (le_orthogonal_orthogonal hB hx)

end LinearMap.BilinForm
