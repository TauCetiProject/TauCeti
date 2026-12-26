/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.UnitTrinomial

/-!
# Monic trinomials

Write an explicit monic trinomial in the coefficient order used by `Polynomial.trinomial`.
-/

public section

open Polynomial

namespace TauCeti

/-- A monic trinomial with constant term `b` in Mathlib's ascending exponent order. -/
theorem X_pow_add_C_mul_X_pow_add_C_eq_trinomial {R : Type*} [Semiring R] (n m : ℕ) (a b : R) :
    X ^ n + C a * X ^ m + C b = trinomial 0 m n b a 1 := by
  simp [trinomial_def, add_comm, add_left_comm]

end TauCeti
