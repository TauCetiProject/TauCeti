/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.Module.Equiv.AutCongr

/-!
# Extending linear automorphisms of a scalar extension along an algebra map

For an `R`-module `M` and an `R`-algebra map `φ : A → B`, every `A`-linear automorphism `g` of
`A ⊗[R] M` extends uniquely to a `B`-linear automorphism of `B ⊗[R] M` which agrees with `g` on
the image of `A ⊗[R] M`. This makes `A ↦ Aut_A (A ⊗[R] M)` a functor from commutative
`R`-algebras to groups, the functor of points of `GL(M)`. The scalars may be commutative
semirings.

## Main declarations

* `TauCeti.baseChangeAutMap`: the group homomorphism `Aut_A (A ⊗[R] M) → Aut_B (B ⊗[R] M)`.
* `TauCeti.baseChangeAutMap_rTensor`: the extension agrees with `g` on the image of `A ⊗[R] M`.
* `TauCeti.eq_baseChangeAutMap_iff`: this property characterizes the extension.
* `TauCeti.baseChangeAutMap_id` and `TauCeti.baseChangeAutMap_comp`: functoriality.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A B C : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [CommSemiring C]
  [Algebra R A] [Algebra R B] [Algebra R C] (M : Type*) [AddCommMonoid M] [Module R M]

/-- The `B`-linear extension to `B ⊗[R] M` of an `A`-linear automorphism of `A ⊗[R] M`, along an
`R`-algebra map `A → B`, as a homomorphism of automorphism groups. -/
noncomputable def baseChangeAutMap (φ : A →ₐ[R] B) :
    (A ⊗[R] M ≃ₗ[A] A ⊗[R] M) →* (B ⊗[R] M ≃ₗ[B] B ⊗[R] M) :=
  letI := (φ : A →+* B).toAlgebra
  haveI : IsScalarTower R A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  (LinearEquiv.autCongr
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M)).toMonoidHom.comp
    { toFun := LinearEquiv.baseChange A B _ _
      map_one' := LinearEquiv.baseChange_one ..
      map_mul' := LinearEquiv.baseChange_mul _ _ _ }

/-- The extended automorphism agrees with the original one on the image of `A ⊗[R] M`. -/
@[simp]
theorem baseChangeAutMap_rTensor (φ : A →ₐ[R] B) (g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M)
    (x : A ⊗[R] M) :
    baseChangeAutMap M φ g (φ.toLinearMap.rTensor M x) = φ.toLinearMap.rTensor M (g x) := by
  let := (φ : A →+* B).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have hφ : IsScalarTower.toAlgHom R A B = φ := AlgHom.ext fun a ↦ by
    rw [IsScalarTower.toAlgHom_apply, RingHom.algebraMap_toAlgebra, RingHom.coe_coe]
  have h (z : A ⊗[R] M) : φ.toLinearMap.rTensor M z =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M (1 ⊗ₜ z) := by
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul, hφ]
  rw [h, h, baseChangeAutMap, MonoidHom.comp_apply]
  simp [LinearEquiv.autCongr_apply_apply]

/-- **The extended automorphism is characterized by its values on the image of `A ⊗[R] M`.** -/
theorem eq_baseChangeAutMap_iff {φ : A →ₐ[R] B} {g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M}
    {g' : B ⊗[R] M ≃ₗ[B] B ⊗[R] M} :
    g' = baseChangeAutMap M φ g ↔
      ∀ x, g' (φ.toLinearMap.rTensor M x) = φ.toLinearMap.rTensor M (g x) := by
  refine ⟨fun h x ↦ h ▸ baseChangeAutMap_rTensor M φ g x, fun h ↦
    LinearEquiv.toLinearMap_injective (LinearMap.ext_one_tmul fun m ↦ ?_)⟩
  have hm : (1 : B) ⊗ₜ[R] m = φ.toLinearMap.rTensor M (1 ⊗ₜ[R] m) := by simp
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hm, h, baseChangeAutMap_rTensor]

@[simp]
theorem baseChangeAutMap_id :
    baseChangeAutMap M (AlgHom.id R A) = MonoidHom.id (A ⊗[R] M ≃ₗ[A] A ⊗[R] M) :=
  MonoidHom.ext fun g ↦ ((eq_baseChangeAutMap_iff M).mpr fun x ↦ by
    simp only [AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply,
      MonoidHom.id_apply]).symm

theorem baseChangeAutMap_comp (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B) :
    baseChangeAutMap M (ψ.comp φ) = (baseChangeAutMap M ψ).comp (baseChangeAutMap M φ) :=
  MonoidHom.ext fun g ↦ ((eq_baseChangeAutMap_iff M).mpr fun x ↦ by
    simp only [AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.comp_apply,
      MonoidHom.comp_apply, baseChangeAutMap_rTensor]).symm

end TauCeti
