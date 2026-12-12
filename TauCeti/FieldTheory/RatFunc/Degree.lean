/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Degrees of polynomial fractions

The integer degree of a polynomial divided by a power of another polynomial
is the difference of the numerator and denominator degrees.
-/

public section

open Polynomial

namespace RatFunc

variable {k : Type*} [Field k]

/-- The degree of a fraction with a power of a polynomial as denominator. -/
theorem intDegree_algebraMap_div_pow {r q : k[X]} (hr : r ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    (algebraMap k[X] (RatFunc k) r / (algebraMap k[X] (RatFunc k) q) ^ n).intDegree =
      (r.natDegree : ℤ) - n * q.natDegree := by
  rw [← map_pow, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hr)
    (RatFunc.algebraMap_ne_zero (pow_ne_zero _ hq)),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_pow, Nat.cast_mul]

end RatFunc
