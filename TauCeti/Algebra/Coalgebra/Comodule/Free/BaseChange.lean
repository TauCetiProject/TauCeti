/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Free.Basic
public import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Base change of free comodules

Let `C` be a finite projective coalgebra over `R`, and let `A` be a commutative `R`-algebra. The
scalar extension to `A` of the free `C`-comodule on an `R`-module `M` is the free
`A ⊗[R] C`-comodule on `A ⊗[R] M`.

## Main declarations

* `TauCeti.Comodule.freeBaseChangeEquiv`: the linear equivalence of underlying modules.
* `TauCeti.Comodule.freeBaseChangeHom`: its inverse, as a morphism of comodules. It is the free lift
  of the inclusion of generators.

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
def freeBaseChangeEquiv :
    A ⊗[R] (WithConv (Module.Dual R C) ⊗[R] M) ≃ₗ[A]
      WithConv (Module.Dual A (A ⊗[R] C)) ⊗[A] (A ⊗[R] M) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange R A _ M ≪≫ₗ
    LinearEquiv.rTensor (A ⊗[R] M)
      ((WithConv.linearEquiv R (Module.Dual R C)).baseChange R A _ _ ≪≫ₗ
        Module.Dual.baseChangeEvaluationEquiv ≪≫ₗ
        (WithConv.linearEquiv A (Module.Dual A (A ⊗[R] C))).symm)

/-- The comparison on pure tensors. -/
@[simp]
theorem freeBaseChangeEquiv_tmul (a : A) (φ : WithConv (Module.Dual R C)) (m : M) :
    freeBaseChangeEquiv R C M A (a ⊗ₜ (φ ⊗ₜ m)) = (a • baseChangeDual A φ) ⊗ₜ (1 ⊗ₜ m) := by
  have h : toConv (Module.Dual.baseChangeEvaluation (a ⊗ₜ[R] φ.ofConv)) = a • baseChangeDual A φ :=
    ofConv_injective <| by simp [Module.Dual.baseChangeEvaluation_tmul_eq_smul]
  simp [freeBaseChangeEquiv, h]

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

/-- The morphism `freeBaseChangeHom` is the inverse of `freeBaseChangeEquiv`. -/
@[simp]
theorem freeBaseChangeHom_toLinearMap :
    letI := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
    (freeBaseChangeHom R C M A).toLinearMap = (freeBaseChangeEquiv R C M A).symm.toLinearMap := by
  let := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
  suffices h : (freeBaseChangeHom R C M A).toLinearMap ∘ₗ
      (freeBaseChangeEquiv R C M A).toLinearMap = .id by
    exact (LinearEquiv.eq_comp_toLinearMap_symm _ _).mpr h
  refine TensorProduct.AlgebraTensorModule.ext fun a z ↦ ?_
  induction z with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul φ m => simp [freeBaseChangeHom, TensorProduct.smul_tmul']

/-- The morphism `freeBaseChangeHom` is an isomorphism. -/
theorem freeBaseChangeHom_bijective :
    letI := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
    Function.Bijective (freeBaseChangeHom R C M A) := by
  let := baseChange (R := R) (H := C) (M := WithConv (Module.Dual R C) ⊗[R] M) A
  rw [← Hom.coe_toLinearMap, freeBaseChangeHom_toLinearMap]
  exact (freeBaseChangeEquiv R C M A).symm.bijective

end TauCeti.Comodule
