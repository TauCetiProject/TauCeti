/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions

import TauCeti.Algebra.Algebra.Epi

/-!
# The counit of the free-forgetful adjunction for modules

The composite of `(ModuleCat.free R).map φ` with the counit of the adjunction `ModuleCat.adj R` is
the linear map `ModuleCat.freeDesc φ` with values `φ` on the generators. In particular the counit
`R[M] ⟶ M` sends the generator `[x]` to `x` (`ModuleCat.adj_counit_app_freeMk`).

If `ℤ ⟶ R` is an epimorphism of rings (`Algebra.IsEpi ℤ R`), a linear map `φ : R[M] ⟶ N` for which
`x ↦ φ [x]` is additive factors through the counit (`ModuleCat.exists_counit_comp_eq`).
-/

public section

universe u

open CategoryTheory

namespace ModuleCat

variable {R : Type u} [Ring R] {M : ModuleCat.{u} R}

/-- The linear map out of the free module with given values `φ` on the generators, as a composite
with the counit of the free-forgetful adjunction. -/
@[reassoc (attr := simp)]
lemma free_map_comp_adj_counit_app {X : Type u} (φ : X ⟶ (forget (ModuleCat R)).obj M) :
    (free R).map φ ≫ (adj R).counit.app M = freeDesc φ := by
  refine ((adj R).homEquiv_counit (g := φ)).symm.trans ?_
  simp

/-- The counit `R[M] ⟶ M` of the free-forgetful adjunction sends the generator `[x]` to `x`. -/
-- The source and target of the counit are given explicitly, with the composite and identity
-- functors evaluated, so that the left-hand side is in simp normal form.
@[simp]
theorem adj_counit_app_freeMk (x : M) :
    ConcreteCategory.hom (X := (free R).obj M) (Y := M) ((adj R).counit.app M) (freeMk x) = x := by
  rw [← (adj R).homEquiv_symm_id]
  simp [adj_homEquiv, freeHomEquiv]

/-- If `ℤ ⟶ R` is an epimorphism of rings, then a linear map `φ : R[M] ⟶ N` for which `x ↦ φ [x]` is
additive factors through the counit `R[M] ⟶ M`. If `ℤ ⟶ R` is surjective, the hypothesis holds by
`Algebra.isEpi_of_surjective_algebraMap`. -/
theorem exists_counit_comp_eq [Algebra.IsEpi ℤ R] {N : ModuleCat.{u} R}
    (φ : (forget (ModuleCat.{u} R) ⋙ free R).obj M ⟶ N)
    (hφ : ∀ x y : M, φ (freeMk (x + y)) = φ (freeMk x) + φ (freeMk y)) :
    ∃ ψ : M ⟶ N, (adj R).counit.app M ≫ ψ = φ := by
  let f : M →ₗ[ℤ] N := (AddMonoidHom.mk' (fun x ↦ φ (freeMk x)) hφ).toIntLinearMap
  refine ⟨ofHom { f with map_smul' := Algebra.IsEpi.linearMap_map_smul f },
    free_hom_ext fun x ↦ ?_⟩
  rw [comp_apply]
  -- By definition `f x` is `φ (freeMk x)`.
  exact congrArg f (adj_counit_app_freeMk x)

end ModuleCat
