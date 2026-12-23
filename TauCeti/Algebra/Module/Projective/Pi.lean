/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite projective modules over a finite product of rings

If a ring `A` is a finite product `∏ B k`, a family of finite projective modules over the factors
`B k` gives a finite projective `A`-module, their product.

## Main results

* `Module.finite_and_projective_pi_of_bijective`: a product of finite projective modules over the
  factors of a finite product of rings is finite projective over the product.
-/

public section

/-- A finite product of finite projective modules `M k` over the factors `B k` of a finite product
decomposition `A ≃ ∏ B k` is finite projective over `A`. -/
theorem Module.finite_and_projective_pi_of_bijective {κ A : Type*} {B : κ → Type*} [Finite κ]
    [CommRing A] [∀ k, CommRing (B k)] [∀ k, Algebra A (B k)]
    (hf : Function.Bijective (RingHom.pi fun k ↦ algebraMap A (B k))) (M : κ → Type*)
    [∀ k, AddCommGroup (M k)] [∀ k, Module A (M k)] [∀ k, Module (B k) (M k)]
    [∀ k, IsScalarTower A (B k) (M k)] [∀ k, Module.Finite (B k) (M k)]
    [∀ k, Module.Projective (B k) (M k)] :
    Module.Finite A (∀ k, M k) ∧ Module.Projective A (∀ k, M k) := by
  classical
  have := Fintype.ofFinite κ
  let e : A ≃ₗ[A] ∀ k, B k := .ofBijective (LinearMap.pi fun k ↦ Algebra.linearMap A (B k)) hf
  -- Each factor `B k` is a direct summand of `A`.
  have (k : κ) : Module.Projective A (B k) :=
    .of_split (e.symm.toLinearMap ∘ₗ LinearMap.single A B k)
      (LinearMap.proj k ∘ₗ e.toLinearMap) (by ext; simp)
  have (k : κ) : Module.Finite A (B k) :=
    .of_surjective (LinearMap.proj k ∘ₗ e.toLinearMap)
      ((Function.surjective_eval k).comp e.surjective)
  have (k : κ) : Module.Finite A (M k) := .trans (B k) _
  have (k : κ) : Module.Projective A (M k) := .trans A (B k) _
  exact ⟨inferInstance, .of_equiv (DirectSum.linearEquivFunOnFintype A κ _)⟩
