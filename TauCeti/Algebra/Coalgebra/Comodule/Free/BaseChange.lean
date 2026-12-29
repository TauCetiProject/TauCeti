/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Free.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Algebra
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of free comodules

Let `C` be a finite projective coalgebra over `R`, and let `A` be a commutative `R`-algebra. The
scalar extension to `A` of the free `C`-comodule on an `R`-module `M` is the free
`A ⊗[R] C`-comodule on `A ⊗[R] M`.

## Main declarations

* `TauCeti.Comodule.baseChangeFreeEquiv`: the linear equivalence of underlying modules.
* `TauCeti.Comodule.freeBaseChangeHom`: its inverse, as a morphism of comodules. It is the free lift
  of the canonical generator map `a ⊗ m ↦ a ⊗ (1 ⊗ m)`.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public noncomputable section

open WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R C M : Type*} (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid C] [Module R C] [Module.Projective R C] [Module.Finite R C]
  [AddCommMonoid M] [Module R M]

variable (R C M) in
/-- The underlying modules of the scalar extension of the free comodule on `M` and of the free
comodule on `A ⊗[R] M` are identified by `a ⊗ (φ ⊗ m) ↦ (a • φ_A) ⊗ (1 ⊗ m)`, where `φ_A` is the
scalar extension of the functional `φ`. -/
def baseChangeFreeEquiv :
    A ⊗[R] (WithConv (Module.Dual R C) ⊗[R] M) ≃ₗ[A]
      WithConv (Module.Dual A (A ⊗[R] C)) ⊗[A] (A ⊗[R] M) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange R A _ M ≪≫ₗ
    (ConvolutionDual.baseChangeLinearEquiv R A C).rTensor (A ⊗[R] M)

/-- The comparison on pure tensors. -/
@[simp]
theorem baseChangeFreeEquiv_tmul (a : A) (φ : WithConv (Module.Dual R C)) (m : M) :
    baseChangeFreeEquiv R C M A (a ⊗ₜ (φ ⊗ₜ m)) = (a • baseChangeDual A φ) ⊗ₜ (1 ⊗ₜ m) := by
  have h : ConvolutionDual.baseChangeLinearEquiv R A C (a ⊗ₜ φ) = a • baseChangeDual A φ := by
    ext
    simp [Algebra.smul_def, mul_comm]
  simp [baseChangeFreeEquiv, h]

/-- The inverse of the comparison on the scalar extension of a functional. -/
@[simp]
theorem baseChangeFreeEquiv_symm_baseChangeDual_tmul (a : A) (φ : WithConv (Module.Dual R C))
    (m : M) : (baseChangeFreeEquiv R C M A).symm (baseChangeDual A φ ⊗ₜ (a ⊗ₜ m)) =
      a ⊗ₜ (φ ⊗ₜ m) := by
  rw [LinearEquiv.symm_apply_eq, baseChangeFreeEquiv_tmul, TensorProduct.smul_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable [Coalgebra R C]

attribute [local instance] free

variable (R C M) in
/-- The morphism from the free comodule on `A ⊗[R] M` to the scalar extension of the free comodule
on `M` which sends the generator `1 ⊗ (a ⊗ m)` to `a ⊗ (1 ⊗ m)`. -/
def freeBaseChangeHom :
    letI := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
    Hom A (A ⊗[R] C) (WithConv (Module.Dual A (A ⊗[R] C)) ⊗[A] (A ⊗[R] M))
      (A ⊗[R] (WithConv (Module.Dual R C) ⊗[R] M)) :=
  letI := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
  Hom.freeLift ((TensorProduct.mk R _ M 1).baseChange A)

/-- The morphism `freeBaseChangeHom` sends the generator `1 ⊗ (a ⊗ m)` to `a ⊗ (1 ⊗ m)`. -/
@[simp]
theorem freeBaseChangeHom_one_tmul (a : A) (m : M) :
    letI := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
    freeBaseChangeHom R C M A (1 ⊗ₜ (a ⊗ₜ m)) = a ⊗ₜ (1 ⊗ₜ m) := by
  simp [freeBaseChangeHom]

/-- The morphism `freeBaseChangeHom` is the inverse of `baseChangeFreeEquiv`. -/
@[simp]
theorem freeBaseChangeHom_toLinearMap :
    letI := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
    (freeBaseChangeHom R C M A).toLinearMap = (baseChangeFreeEquiv R C M A).symm.toLinearMap := by
  let := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
  suffices h : (freeBaseChangeHom R C M A).toLinearMap ∘ₗ
      (baseChangeFreeEquiv R C M A).toLinearMap = .id by
    exact (LinearEquiv.eq_comp_toLinearMap_symm _ _).mpr h
  refine LinearMap.ext_one_tmul_tmul fun φ m ↦ ?_
  simp [freeBaseChangeHom, TensorProduct.smul_tmul']

/-- The inverse of the comparison on the generators of the free comodule on `A ⊗[R] M`. -/
@[simp]
theorem baseChangeFreeEquiv_symm_one_tmul (a : A) (m : M) :
    (baseChangeFreeEquiv R C M A).symm (1 ⊗ₜ (a ⊗ₜ m)) = a ⊗ₜ (1 ⊗ₜ m) :=
  (LinearMap.congr_fun (freeBaseChangeHom_toLinearMap A) _).symm.trans
    (freeBaseChangeHom_one_tmul A a m)

/-- The morphism `freeBaseChangeHom` is an isomorphism. -/
theorem freeBaseChangeHom_bijective :
    letI := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
    Function.Bijective (freeBaseChangeHom R C M A) := by
  let := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
  rw [← Hom.coe_toLinearMap, freeBaseChangeHom_toLinearMap]
  exact (baseChangeFreeEquiv R C M A).symm.bijective

end TauCeti.Comodule
