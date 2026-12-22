/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Parity

/-!
# Square roots of one along a chain of squarings

In a ring without zero divisors the square roots of `1` are `1` and `-1` (Mathlib's
`sq_eq_one_iff`). Along the chain of successive squares `x ^ t, x ^ (t * 2), …, x ^ (t * 2 ^ h)`,
the term before the first `1`, if there is one, is therefore `-1`. This is the step behind the
strong probable-prime (Miller–Rabin) test. Conversely, in any monoid with a distributive negation,
either alternative forces `x ^ (t * 2 ^ h) = 1`, so a base passing the strong test passes the
Fermat test.

## Main results

* `TauCeti.pow_eq_one_or_exists_pow_mul_two_pow_eq_neg_one`: if `x ^ (t * 2 ^ h) = 1`, then
  `x ^ t = 1` or `x ^ (t * 2 ^ j) = -1` for some `j < h`.
* `TauCeti.pow_mul_two_pow_eq_one`: conversely, if `x ^ t = 1` or `x ^ (t * 2 ^ j) = -1` for some
  `j < h`, then `x ^ (t * 2 ^ h) = 1`.
-/

public section

namespace TauCeti

/-- In a ring without zero divisors, if `x ^ (t * 2 ^ h) = 1` then `x ^ t = 1` or
`x ^ (t * 2 ^ j) = -1` for some `j < h`. -/
theorem pow_eq_one_or_exists_pow_mul_two_pow_eq_neg_one {R : Type*} [Ring R] [NoZeroDivisors R]
    {x : R} {t h : ℕ} (hx : x ^ (t * 2 ^ h) = 1) :
    x ^ t = 1 ∨ ∃ j < h, x ^ (t * 2 ^ j) = -1 := by
  induction h with
  | zero => simpa using hx
  | succ h ih =>
    -- `x ^ (t * 2 ^ h)` is a square root of `1`, hence `1` or `-1`.
    rw [Nat.pow_succ, ← Nat.mul_assoc, pow_mul] at hx
    rcases sq_eq_one_iff.1 hx with h1 | h1
    · exact (ih h1).imp_right fun ⟨j, hj, hneg⟩ ↦ ⟨j, by omega, hneg⟩
    · exact .inr ⟨h, by omega, h1⟩

/-- If `x ^ t = 1`, or `x ^ (t * 2 ^ j) = -1` for some `j < h`, then `x ^ (t * 2 ^ h) = 1`: the
converse of `TauCeti.pow_eq_one_or_exists_pow_mul_two_pow_eq_neg_one`, valid in any monoid with
a distributive negation. -/
theorem pow_mul_two_pow_eq_one {M : Type*} [Monoid M] [HasDistribNeg M] {x : M} {t h : ℕ}
    (hx : x ^ t = 1 ∨ ∃ j < h, x ^ (t * 2 ^ j) = -1) : x ^ (t * 2 ^ h) = 1 := by
  rcases hx with hx | ⟨j, hj, hx⟩
  · rw [pow_mul, hx, one_pow]
  · rw [← Nat.add_sub_cancel' (Nat.le_of_lt hj), Nat.pow_add, ← Nat.mul_assoc, pow_mul, hx,
      Even.neg_one_pow (Nat.even_pow.2 ⟨even_two, by omega⟩)]

end TauCeti
