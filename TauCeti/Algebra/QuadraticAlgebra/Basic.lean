/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination

/-!
# Basic facts about quadratic algebras

For the quadratic algebra `R[√r]` over any commutative semiring, powers of the generator
alternate between scalars at even exponents and scalar multiples of the generator at odd
exponents. These formulas include exponent zero and do not require finite-field hypotheses.
The real coordinate projection also transfers `NeZero (2)` from the base semiring to the
quadratic algebra. For the parameters `-1` and `1`, `omega_sq_sub_omega_add_one` gives the
Eisenstein relation and `omega_one_pow_three` computes the cube of the generator.
-/

public section

namespace QuadraticAlgebra

/-- Nonvanishing of `2` in the base semiring implies nonvanishing in the quadratic algebra. -/
instance {R : Type*} [AddCommMonoidWithOne R] [NeZero (2 : R)] (a b : R) :
    NeZero (2 : QuadraticAlgebra R a b) :=
  ⟨fun h => NeZero.ne (2 : R) (by simpa using congrArg re h)⟩

/-- For odd `n`, the `n`-th power of the generator of `R[√r]` is `r ^ (n / 2) • ω`. -/
theorem omega_pow_of_odd {R : Type*} [CommSemiring R] {r : R} {n : ℕ} (hn : Odd n) :
    (ω : QuadraticAlgebra R r 0) ^ n = r ^ (n / 2) • ω := by
  conv_lhs => rw [← Nat.two_mul_div_two_add_one_of_odd hn]
  rw [pow_succ, pow_mul, sq, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero,
    ← map_pow, ← Algebra.smul_def]

/-- For even `n`, the `n`-th power of the generator of `R[√r]` is the scalar `r ^ (n / 2)`. -/
theorem omega_pow_of_even {R : Type*} [CommSemiring R] {r : R} {n : ℕ} (hn : Even n) :
    (ω : QuadraticAlgebra R r 0) ^ n = algebraMap R _ (r ^ (n / 2)) := by
  conv_lhs => rw [← Nat.two_mul_div_two_of_even hn]
  rw [pow_mul, sq, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero, ← map_pow]

/-- The coordinate generator `ω` for parameters `-1` and `1` satisfies `ω² - ω + 1 = 0`. -/
theorem omega_sq_sub_omega_add_one {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 1) ^ 2 - ω + 1 = 0 := by
  simp [omega_pow_two_eq_add]

/-- The coordinate generator `ω` for parameters `-1` and `1` cubes to `-1`. -/
theorem omega_one_pow_three {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 1) ^ 3 = -1 := by
  linear_combination ((ω : QuadraticAlgebra R (-1) 1) + 1) *
    (omega_sq_sub_omega_add_one (R := R))

end QuadraticAlgebra
