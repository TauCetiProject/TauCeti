/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Linear maps with an additive inverse

Over a semiring, a linear map between modules need not have an additive inverse. This file shows
that it has one exactly when each of its values has one: additive inverses are unique, so the
pointwise inverses are again linear.

## Main results

* `LinearMap.isAddUnit_iff`: `IsAddUnit f ↔ ∀ m, IsAddUnit (f m)`.
-/

public section

/-- A linear map has an additive inverse exactly when all of its values do. -/
@[simp]
theorem LinearMap.isAddUnit_iff {R S M N : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] {f : M →ₛₗ[σ] N} :
    IsAddUnit f ↔ ∀ m, IsAddUnit (f m) := by
  refine ⟨fun h m ↦ h.map (LinearMap.evalAddMonoidHom m), fun h ↦ ?_⟩
  choose g hg using fun m ↦ (h m).exists_neg
  have eq {m : M} {n : N} (hn : f m + n = 0) : g m = n :=
    left_neg_eq_right_neg ((add_comm _ _).trans (hg m)) hn
  refine .of_add_eq_zero
    { toFun := g
      map_add' := fun x y ↦ eq (by rw [map_add, add_add_add_comm, hg, hg, add_zero])
      map_smul' := fun r x ↦ eq (by rw [map_smulₛₗ, ← smul_add, hg, smul_zero]) }
    (LinearMap.ext hg)
