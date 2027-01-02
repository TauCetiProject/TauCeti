/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Cast.Basic

/-!
# Pascal's rule for scaled binomial coefficients and for differences

The scaled binomial coefficients `C(n, k) t ^ (n - k)`, which are the coefficients of
`(X + t) ^ n`, satisfy a form of Pascal's rule in which one of the two terms is multiplied by `t`.

The differences `C(n, i) - C(n, n + 1 - i)` satisfy Pascal's rule, as the binomial coefficients
do. For `1 ≤ i ≤ n + 1` they are `C(n, i) - C(n, i - 1)`, by the symmetry
`C(n, n + 1 - i) = C(n, i - 1)`, and at `i = 0` the difference is `1`. They are the coefficients of
the powers of `X` in terms of the Dickson polynomials of the second kind
(`TauCeti.X_pow_eq_sum_dickson_two`).

## Main results

* `Nat.cast_choose_succ_succ_mul_pow`: the scaled coefficient for `n + 1` and `k + 1` is the sum of
  the one for `n` and `k` and of `t` times the one for `n` and `k + 1`.
* `Nat.choose_succ_succ_sub_choose_succ_sub`: for `i ≤ n`, the difference for `n + 1` and `i + 1`
  is the sum of the differences for `n` and `i + 1` and for `n` and `i`.
-/

public section

namespace Nat

/-- **Pascal's rule for the scaled binomial coefficients `C(n, k) t ^ (n - k)`**, in any semiring.
For `t = 1` it is `Nat.choose_succ_succ`. -/
theorem cast_choose_succ_succ_mul_pow {R : Type*} [Semiring R] (n k : ℕ) (t : R) :
    ((n + 1).choose (k + 1) : R) * t ^ (n - k) =
      n.choose k * t ^ (n - k) + n.choose (k + 1) * t ^ (n - (k + 1)) * t := by
  rcases le_or_gt n k with h | h
  · simp [choose_succ_succ, choose_eq_zero_of_lt (lt_succ_of_le h)]
  · rw [mul_assoc, ← pow_succ, show n - (k + 1) + 1 = n - k by omega, choose_succ_succ, cast_add,
      add_mul]

/-- **Pascal's rule for the differences `C(n, i) - C(n, n + 1 - i)`**: for `i ≤ n`, the difference
for `n + 1` and `i + 1` is the sum of those for `n` and `i + 1` and for `n` and `i`, by Pascal's
rule for its two binomial coefficients. For `1 ≤ i ≤ n + 1`, `C(n, n + 1 - i) = C(n, i - 1)`
(`Nat.choose_symm`), so there these are the differences `C(n, i) - C(n, i - 1)`. -/
theorem choose_succ_succ_sub_choose_succ_sub {n i : ℕ} (hi : i ≤ n) :
    ((n + 1).choose (i + 1) : ℤ) - (n + 1).choose (n + 1 - i) =
      ((n.choose (i + 1) : ℤ) - n.choose (n - i)) + ((n.choose i : ℤ) - n.choose (n + 1 - i)) := by
  rw [show n + 1 - i = n - i + 1 by omega, choose_succ_succ', choose_succ_succ']
  push_cast
  omega

end Nat
