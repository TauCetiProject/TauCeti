/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TauCeti.Data.Nat.Cast.IsUnit
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite products of natural numbers casting to units

`IsUnit.natCast_prod_iff` tests invertibility in a semiring by casting the factors separately.
The product is taken in `ℕ`, so the semiring need not be commutative.
-/

public section

/-- A finite product of natural numbers casts to a unit in a semiring if and only if each
factor casts to a unit. -/
@[simp]
theorem IsUnit.natCast_prod_iff {ι R : Type*} [Semiring R] {s : Finset ι} {f : ι → ℕ} :
    IsUnit ((∏ i ∈ s, f i : ℕ) : R) ↔ ∀ i ∈ s, IsUnit (f i : R) := by
  refine ⟨fun h i hi ↦ h.natCast_of_dvd (Finset.dvd_prod_of_mem f hi), ?_⟩
  intro h
  apply Finset.prod_induction f (fun a : ℕ ↦ IsUnit (a : R))
  · intro a b ha hb
    rw [Nat.cast_mul]
    exact ha.mul hb
  · simp
  · exact h
