/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Ring homomorphisms between semirings of different characteristic

A division semiring of characteristic zero has no ring homomorphism to a nontrivial semiring of
positive characteristic `p`. Such a homomorphism would send the invertible element `p` to zero: the
kernel of a ring homomorphism to a semiring of characteristic `p` contains `p`.

## Main results

* `TauCeti.isEmpty_ringHom_of_charZero_of_charP`: there is no such homomorphism.
* `RingHom.natCast_mem_ker`: `p` lies in the kernel of a ring homomorphism to a semiring of
  characteristic `p`.
-/

public section

/-- There is no ring homomorphism from a division semiring of characteristic zero to a nontrivial
semiring of positive characteristic. -/
theorem TauCeti.isEmpty_ringHom_of_charZero_of_charP (F K : Type*) [DivisionSemiring F] [CharZero F]
    [NonAssocSemiring K] [Nontrivial K] (p : ℕ) [CharP K p] (hp : p ≠ 0) : IsEmpty (F →+* K) :=
  ⟨fun g => one_ne_zero (α := K) <| calc
    1 = g (p * (p : F)⁻¹) := by rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp), map_one]
    _ = 0 := by rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]⟩

/-- The kernel of a ring homomorphism to a semiring of characteristic `p` contains `p`. -/
theorem RingHom.natCast_mem_ker {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : ℕ)
    [CharP S p] : (p : R) ∈ RingHom.ker f := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
