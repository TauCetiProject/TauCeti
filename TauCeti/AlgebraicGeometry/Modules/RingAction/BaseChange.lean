/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.AlgebraicGeometry.Modules.RingAction

/-!
# Sections over `𝒪_S ⊗ R` under isomorphism and base change

Let `M` be a sheaf of modules on a scheme `S` with an action `act : R →+* End M` of a ring `R`. The
sections of `M` over an open `U` form a module over `Γ(S, U) ⊗[ℤ] R`. This file compares these
modules along an equivariant isomorphism, and along a morphism `f : T ⟶ S`: over affine opens
`V ≤ f⁻¹ U`, the sections of `f^* M` are the base change of the sections of `M` along
`Γ(S, U) ⊗ R → Γ(T, V) ⊗ R`. Properties of modules over `𝒪_S ⊗ R` that are invariant under
isomorphism and base change, such as being free or projective, transfer through these comparisons.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.sectionsTensorLinearEquiv`: an equivariant isomorphism is linear
  over `Γ(S, U) ⊗ R` on sections over `U`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_algHom_pullbackSectionsLE_smul`: the comparison of
  sections of `M` and `f^* M` as modules over `Γ(S, U) ⊗ R` and `Γ(T, V) ⊗ R`.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {M : S.Modules} {R : Type*} [Ring R]

/-- An `R`-equivariant isomorphism `e : M ≅ N` induces an isomorphism of the sections over `U` that
is linear over `Γ(S, U) ⊗[ℤ] R`. -/
def sectionsTensorLinearEquiv {N : S.Modules} {act : R →+* End M} {actN : R →+* End N}
    (e : M ≅ N) (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) (U : S.Opens) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule actN U
    Γ(M, U) ≃ₗ[Γ(S, U) ⊗[ℤ] R] Γ(N, U) :=
  letI := sectionsTensorModule act U
  letI := sectionsTensorModule actN U
  { toFun := e.hom.app U
    map_add' := map_add _
    map_smul' t m := by
      rw [RingHom.id_apply, sectionsTensorModule_smul, sectionsTensorModule_smul]
      exact app_sectionsTensorAction_of_comm he U t m
    invFun := e.inv.app U
    left_inv := e.modules_hom_inv_id_app_apply U
    right_inv := e.modules_inv_hom_id_app_apply U }

@[simp]
theorem sectionsTensorLinearEquiv_apply {N : S.Modules} {act : R →+* End M} {actN : R →+* End N}
    (e : M ≅ N) (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) (U : S.Opens)
    (m : Γ(M, U)) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule actN U
    sectionsTensorLinearEquiv e he U m = e.hom.app U m :=
  (rfl)

/-- **Base change of sections over `𝒪_S ⊗ R`**: let `U` be an open of `S` and `V ≤ f⁻¹ U` an open
of `T`. The ring `Γ(T, V) ⊗ R` is the base change of `Γ(S, U) ⊗ R` to `Γ(T, V)` through a
homomorphism `φ`, and pulling back sections of `M` over `U` to sections of `f^* M` over `V` is
semilinear along `φ`. For `U` and `V` affine and `M` quasi-coherent, the latter is also a base
change to `Γ(T, V)` (`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE_appLE`). -/
theorem exists_algHom_pullbackSectionsLE_smul (act : R →+* End M) {T : Scheme.{u}} (f : T ⟶ S)
    {U : S.Opens} {V : T.Opens} (hVU : V ≤ f ⁻¹ᵁ U) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule (pullbackAction act f) V
    ∃ φ : Γ(S, U) ⊗[ℤ] R →ₐ[Γ(S, U)] Γ(T, V) ⊗[ℤ] R,
      IsBaseChange Γ(T, V) φ.toLinearMap ∧
        ∀ a (m : Γ(M, U)),
          f.pullbackSectionsLE M U V hVU (a • m) = φ a • f.pullbackSectionsLE M U V hVU m := by
  let := (f.appLE U V hVU).hom.toAlgebra
  let φ : Γ(S, U) ⊗[ℤ] R →ₐ[Γ(S, U)] Γ(T, V) ⊗[ℤ] R :=
    Algebra.TensorProduct.map (Algebra.ofId Γ(S, U) Γ(T, V)) (.id ℤ R)
  have hφ_apply (a : Γ(S, U) ⊗[ℤ] R) :
      φ a = Algebra.TensorProduct.map (f.appLE U V hVU).hom.toIntAlgHom (.id ℤ R) a := by
    induction a using TensorProduct.inductionOn with
    | tmul s r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.ofId_apply,
        RingHom.algebraMap_toAlgebra, RingHom.toIntAlgHom_apply]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine ⟨φ, isBaseChange_tensorProduct_map (R := ℤ) (P := R) _
    (IsBaseChange.linearMap Γ(S, U) Γ(T, V)), fun a m ↦ ?_⟩
  rw [sectionsTensorModule_smul, sectionsTensorModule_smul, hφ_apply]
  exact pullbackSectionsLE_sectionsTensorAction act f hVU a m

end AlgebraicGeometry.Scheme.Modules
