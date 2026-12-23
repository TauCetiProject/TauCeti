/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Finite composites of linear maps

The maps run from higher indices to lower indices, so the first map in the list acts last.
-/

public section

namespace TauCeti

variable {R : Type*} [Semiring R]

/-- Compose a finite string of linear maps, with the last input acting first. -/
def composeFinLinearMap : {n : ℕ} → (X : Fin (n + 1) → Type*) →
    [∀ i, AddCommMonoid (X i)] → [∀ i, Module R (X i)] →
    (∀ i : Fin n, X i.succ →ₗ[R] X i.castSucc) → (X (Fin.last n) →ₗ[R] X 0)
  | 0, _, _, _, _ => LinearMap.id
  | n + 1, X, _, _, f =>
    (f 0).comp (composeFinLinearMap (n := n) (fun i ↦ X i.succ) (fun i ↦ f i.succ))

/-- The empty composite is the identity. -/
@[simp]
theorem composeFinLinearMap_zero (X : Fin 1 → Type*)
    [∀ i, AddCommMonoid (X i)] [∀ i, Module R (X i)]
    (f : ∀ i : Fin 0, X i.succ →ₗ[R] X i.castSucc) :
    composeFinLinearMap X f = LinearMap.id := (rfl)

/-- Peel off the leftmost factor of a nonempty composite. -/
theorem composeFinLinearMap_succ {n : ℕ} (X : Fin (n + 2) → Type*)
    [∀ i, AddCommMonoid (X i)] [∀ i, Module R (X i)]
    (f : ∀ i : Fin (n + 1), X i.succ →ₗ[R] X i.castSucc) :
    composeFinLinearMap X f =
      (f 0).comp (composeFinLinearMap (n := n) (fun i ↦ X i.succ) (fun i ↦ f i.succ)) :=
  (rfl)

end TauCeti
