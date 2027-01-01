/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Sums of two squares in prime characteristic

The proof of `CharP.sq_add_sq` extends to rings with zero divisors when the characteristic
is prime. Taking the integer to be `-1` gives a point on the conic `x² + y² + 1 = 0`.
-/

public section

/-- In a ring of prime characteristic, every integer is a sum of squares of two natural numbers.
Unlike `CharP.sq_add_sq`, this does not require the ring to be a domain. -/
theorem CharP.exists_sq_add_sq_eq_intCast (R : Type*) [Ring R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (n : ℤ) : ∃ a b : ℕ, (a : R) ^ 2 + (b : R) ^ 2 = n := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p n
  refine ⟨a.val, b.val, ?_⟩
  simpa using congr(ZMod.castHom dvd_rfl R $hab)

/-- A semiring of prime characteristic, in particular every finite field, has a solution of
`x² + y² + 1 = 0`. -/
theorem CharP.exists_sq_add_sq_add_one_eq_zero (R : Type*) [Semiring R] (p : ℕ)
    [Fact p.Prime] [CharP R p] : ∃ x y : R, x ^ 2 + y ^ 2 + 1 = 0 := by
  obtain ⟨a, b, h⟩ := CharP.exists_sq_add_sq_eq_intCast (ZMod p) p (-1)
  refine ⟨a, b, ?_⟩
  have hd : p ∣ a ^ 2 + b ^ 2 + 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod p) p]
    simp [h]
  simpa using (CharP.cast_eq_zero_iff R p _).mpr hd
