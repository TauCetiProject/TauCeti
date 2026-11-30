/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Primitive roots in quadratic algebras

`QuadraticAlgebra.isPrimitiveRoot_omega_gaussian` and
`QuadraticAlgebra.isPrimitiveRoot_omega_eisenstein` compute the orders of the Gaussian and
Eisenstein coordinates over a commutative ring where `2 ≠ 0`. The proofs use the prime-power
order criterion and `TauCeti.isPrimitiveRoot_six_of_sq_eq_sub_one`, respectively.
-/

public section

namespace QuadraticAlgebra

/-- The Gaussian coordinate is a primitive fourth root of unity when `2 ≠ 0` in the base ring. -/
theorem isPrimitiveRoot_omega_gaussian {R : Type*} [CommRing R] [NeZero ((2 : ℕ) : R)] :
    IsPrimitiveRoot (ω : QuadraticAlgebra R (-1) 0) 4 := by
  have hsq : (ω : QuadraticAlgebra R (-1) 0) ^ 2 = -1 := by
    rw [omega_pow_two_eq_add, neg_one_smul, zero_smul, add_zero]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_)
  · rw [pow_one, hsq]
    intro h
    have hr : (-1 : R) = 1 := by simpa using congrArg re h
    exact NeZero.ne (2 : R) (by rw [← one_add_one_eq_two, neg_eq_iff_add_eq_zero.mp hr])
  · have hexp : (2 ^ (1 + 1) : ℕ) = 2 * 2 := rfl
    rw [hexp, pow_mul, hsq, neg_sq, one_pow]

/-- The Eisenstein coordinate is a primitive sixth root of unity when `2 ≠ 0` in the base ring. -/
theorem isPrimitiveRoot_omega_eisenstein {R : Type*} [CommRing R] [NeZero ((2 : ℕ) : R)] :
    IsPrimitiveRoot (ω : QuadraticAlgebra R (-1) 1) 6 := by
  have : NeZero (2 : QuadraticAlgebra R (-1) 1) :=
    ⟨fun h ↦ NeZero.ne (2 : R) (by simpa using congrArg re h)⟩
  have hsq : (ω : QuadraticAlgebra R (-1) 1) ^ 2 = ω - 1 := by
    rw [omega_pow_two_eq_add, neg_one_smul, one_smul, sub_eq_add_neg, add_comm]
  apply TauCeti.isPrimitiveRoot_six_of_sq_eq_sub_one hsq
  intro h
  have hi : (1 : R) = 0 := by simpa using congrArg im (hsq.symm.trans h)
  exact NeZero.ne (2 : R) (by rw [← one_add_one_eq_two, hi, add_zero])

end QuadraticAlgebra
