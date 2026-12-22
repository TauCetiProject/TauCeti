/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Duals of base changes of finite projective modules

The scalar-extension equivalence for duals of finite projective modules identifies the
canonical dual map of an arbitrary module base change as a base change. Cancelling an
intermediate scalar extension preserves the evaluation pairing of the module and its dual.
-/

public section

universe u v w x

open Module TensorProduct TauCeti.Module.Dual

namespace IsBaseChange

variable {R : Type u} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]
  {S : Type w} [CommSemiring S] [Algebra R S] {N : Type x} [AddCommMonoid N]
  [Module S N] [Module R N] [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)

/-- The dual map of a base change of a finite projective module is a base change, via the
scalar-extension equivalence on duals. -/
theorem dual_of_finite_projective [Module.Finite R M] [Module.Projective R M] :
    IsBaseChange S hf.toDual := by
  refine IsBaseChange.of_equiv
    ((baseChangeEvaluationEquiv (R := R) (A := S) (M := M)).trans (Module.Dual.congr hf.equiv)) ?_
  intro φ
  simp [baseChangeEvaluation_one_tmul, hf.toDual_apply]

variable {A : Type*} [CommSemiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- Cancelling an intermediate base change on a module and its dual preserves their
scalar-extended evaluation pairing. -/
@[simp]
theorem baseChangeEvaluation_cancelBaseChange [Module.Finite R M] [Module.Projective R M]
    (ξ : A ⊗[S] Module.Dual S N) (x : A ⊗[S] N) :
    baseChangeEvaluation (hf.dual_of_finite_projective.cancelBaseChange A A ξ)
      (hf.cancelBaseChange A A x) = baseChangeEvaluation ξ x := by
  induction ξ using hf.dual_of_finite_projective.tensorProduct_induction A with
  | add ξ₁ ξ₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a φ =>
    induction x using hf.tensorProduct_induction A with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b m => simp [IsBaseChange.toDual_comp_apply, ← IsScalarTower.algebraMap_apply]

end IsBaseChange
