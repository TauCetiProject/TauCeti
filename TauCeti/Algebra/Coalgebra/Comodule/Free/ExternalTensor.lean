/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Free.Basic
public import TauCeti.Algebra.Coalgebra.Convolution.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Dual

/-!
# External tensor products of free comodules

Let `B` and `C` be finite projective coalgebras over `R`. The external tensor product of the free
`B`-comodule on `M` and the free `C`-comodule on `N` is the free `B ⊗[R] C`-comodule on `M ⊗[R] N`.
In particular the free `B ⊗[R] C`-comodule on any module `M` is an external tensor product, of the
free `B`-comodule on `M` and the free `C`-comodule on `R`.

## Main declarations

* `TauCeti.Comodule.externalTensorFreeEquiv`: the linear equivalence of underlying modules.
* `TauCeti.Comodule.map_externalCoact_externalTensorFreeEquiv`: it intertwines the coactions.
* `TauCeti.ComoduleCat.externalTensorFreeIso`: the resulting isomorphism of comodules.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R B C M N : Type*} [CommSemiring R]
  [AddCommMonoid B] [Module R B] [Module.Projective R B] [Module.Finite R B]
  [AddCommMonoid C] [Module R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

variable (R B C M N) in
/-- The underlying modules of the external tensor product of two free comodules and of the free
comodule on the tensor product are identified by
`(φ ⊗ m) ⊗ (ψ ⊗ n) ↦ (φ ⊗ ψ) ⊗ (m ⊗ n)`. -/
def externalTensorFreeEquiv :
    (WithConv (Module.Dual R B) ⊗[R] M) ⊗[R] (WithConv (Module.Dual R C) ⊗[R] N) ≃ₗ[R]
      WithConv (Module.Dual R (B ⊗[R] C)) ⊗[R] (M ⊗[R] N) :=
  TensorProduct.tensorTensorTensorComm R _ M _ N ≪≫ₗ
    (mulTensorEquiv R B C).rTensor (M ⊗[R] N)

/-- The comparison on pure tensors. -/
@[simp]
theorem externalTensorFreeEquiv_tmul (φ : WithConv (Module.Dual R B)) (m : M)
    (ψ : WithConv (Module.Dual R C)) (n : N) :
    externalTensorFreeEquiv R B C M N ((φ ⊗ₜ m) ⊗ₜ (ψ ⊗ₜ n)) = mulTensor φ ψ ⊗ₜ (m ⊗ₜ n) := by
  simp [externalTensorFreeEquiv]

/-- The inverse comparison on pure tensors. -/
@[simp]
theorem externalTensorFreeEquiv_symm_tmul (φ : WithConv (Module.Dual R B)) (m : M)
    (ψ : WithConv (Module.Dual R C)) (n : N) :
    (externalTensorFreeEquiv R B C M N).symm (mulTensor φ ψ ⊗ₜ (m ⊗ₜ n)) =
      (φ ⊗ₜ m) ⊗ₜ (ψ ⊗ₜ n) := by
  rw [← externalTensorFreeEquiv_tmul, LinearEquiv.symm_apply_apply]

variable [Coalgebra R B] [Coalgebra R C] [Module.Projective R C] [Module.Finite R C]

attribute [local instance] free externalTensor

/-- The external tensor product of free comodules is the free comodule on the tensor product: the
comparison of underlying modules intertwines the two coactions. -/
theorem map_externalCoact_externalTensorFreeEquiv :
    TensorProduct.map (externalTensorFreeEquiv R B C M N).toLinearMap LinearMap.id ∘ₗ
        coact (R := R) (C := B ⊗[R] C) =
      coact (R := R) (C := B ⊗[R] C) ∘ₗ (externalTensorFreeEquiv R B C M N).toLinearMap := by
  refine TensorProduct.ext_fourfold' fun φ m ψ n ↦
    TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun χ ↦ ?_
  obtain ⟨t, rfl⟩ := TensorProduct.dualDistrib_bijective_of_finite_projective_left.surjective χ
  simp only [LinearMap.comp_apply, LinearMap.tensorComponent_map, LinearMap.comp_id,
    LinearEquiv.coe_toLinearMap, tensorComponent_free_coact, externalTensorFreeEquiv_tmul,
    externalTensor_coact, externalCoact_tmul]
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, hs, ht, toConv_add, add_smul]
  | tmul α β =>
    have h : toConv (TensorProduct.dualDistrib R B C (α ⊗ₜ β)) =
        mulTensor (toConv α) (toConv β) :=
      ofConv_injective (TensorProduct.ext' fun b c ↦ by simp)
    rw [h, LinearMap.tensorComponent_dualDistrib_tensorTensorTensorComm]
    simp [tensorComponent_free_coact, TensorProduct.smul_tmul']

end TauCeti.Comodule

namespace TauCeti.ComoduleCat

universe u v₁ v₂ x y

variable (R : Type u) [CommSemiring R]
  (B : Type v₁) [AddCommMonoid B] [Module R B] [Coalgebra R B] [Module.Projective R B]
  [Module.Finite R B]
  (C : Type v₂) [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Projective R C]
  [Module.Finite R C]
  (M : Type x) [AddCommMonoid M] [Module R M] (N : Type y) [AddCommMonoid N] [Module R N]

attribute [local instance] Comodule.free Comodule.externalTensor

/-- The external tensor product of the free comodules on `M` and `N` is isomorphic to the free
comodule on `M ⊗[R] N`. -/
def externalTensorFreeIso :
    of R (B ⊗[R] C) ((WithConv (Module.Dual R B) ⊗[R] M) ⊗[R] (WithConv (Module.Dual R C) ⊗[R] N)) ≅
      of R (B ⊗[R] C) (WithConv (Module.Dual R (B ⊗[R] C)) ⊗[R] (M ⊗[R] N)) :=
  isoOfLinearEquiv R (B ⊗[R] C) (Comodule.externalTensorFreeEquiv R B C M N)
    Comodule.map_externalCoact_externalTensorFreeEquiv

/-- The isomorphism `externalTensorFreeIso` is `externalTensorFreeEquiv` on underlying modules. -/
@[simp]
theorem externalTensorFreeIso_hom_toLinearMap :
    (externalTensorFreeIso R B C M N).hom.toLinearMap =
      (Comodule.externalTensorFreeEquiv R B C M N).toLinearMap := (rfl)

/-- The inverse of `externalTensorFreeIso` is the inverse of `externalTensorFreeEquiv` on
underlying modules. -/
@[simp]
theorem externalTensorFreeIso_inv_toLinearMap :
    (externalTensorFreeIso R B C M N).inv.toLinearMap =
      (Comodule.externalTensorFreeEquiv R B C M N).symm.toLinearMap := (rfl)

end TauCeti.ComoduleCat
