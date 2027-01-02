/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# The binomial theorem in factorial form

In a semifield of characteristic zero, dividing the binomial theorem by `n!` turns the binomial
coefficients into products of reciprocal factorials:
$$\frac{(x + y)^n}{n!} = \sum_{i \le n} \frac{x^i}{i!} \frac{y^{n-i}}{(n-i)!}.$$
This is the form in which the binomial theorem moves the base point of a Taylor polynomial or of
an integral remainder with kernel `(x - s)^n / n!`.

## Main results

* `Nat.add_pow_div_factorial`: `(x + y)^n / n! = ∑_{i ≤ n} x^i / i! * (y^(n-i) / (n-i)!)`.
-/

public section

open Finset
open scoped Nat

namespace Nat

/-- **The binomial theorem in factorial form**: in a semifield of characteristic zero,
`(x + y)^n / n! = ∑_{i ≤ n} x^i / i! * (y^(n-i) / (n-i)!)`. -/
theorem add_pow_div_factorial {K : Type*} [Semifield K] [CharZero K] (x y : K) (n : ℕ) :
    (x + y) ^ n / n ! = ∑ i ∈ range (n + 1), x ^ i / i ! * (y ^ (n - i) / (n - i)!) := by
  rw [add_pow, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose K (Nat.le_of_lt_succ (mem_range.1 hi))]
  have h1 : (i ! : K) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  have h2 : ((n - i)! : K) ≠ 0 := Nat.cast_ne_zero.2 (n - i).factorial_ne_zero
  have h3 : (n ! : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  field_simp

end Nat
