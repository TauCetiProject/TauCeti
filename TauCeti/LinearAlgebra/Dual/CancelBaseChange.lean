/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Cancellation of base change in dual evaluation

When scalar extension commutes with the dual of a module, cancelling an intermediate
scalar extension preserves the evaluation pairing of the module and its dual.
-/

public section

universe u v w x

open Module TensorProduct TauCeti.Module.Dual

namespace IsBaseChange

variable {R : Type u} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]
  {S : Type w} [CommSemiring S] [Algebra R S] {N : Type x} [AddCommMonoid N]
  [Module S N] [Module R N] [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)

variable {A : Type*} [CommSemiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- Cancelling an intermediate base change on a module and its dual preserves their
scalar-extended evaluation pairing. -/
@[simp]
theorem baseChangeEvaluation_cancelBaseChange (hd : IsBaseChange S hf.toDual)
    (ξ : A ⊗[S] Module.Dual S N) (x : A ⊗[S] N) :
    baseChangeEvaluation (hd.cancelBaseChange A A ξ)
      (hf.cancelBaseChange A A x) = baseChangeEvaluation ξ x := by
  induction ξ using hd.tensorProduct_induction A with
  | add ξ₁ ξ₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a φ =>
    induction x using hf.tensorProduct_induction A with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b m => simp [IsBaseChange.toDual_comp_apply, ← IsScalarTower.algebraMap_apply]

end IsBaseChange
