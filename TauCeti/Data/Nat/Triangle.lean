/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Triangular numbers

The triangular numbers `m (m + 1) / 2` are strictly increasing in `m`, so each natural number is
the triangular number of at most one `m`, and `m ≤ m (m + 1) / 2`.

## Main results

* `Nat.mul_succ_div_two_eq_add_mul_sub_one_div_two`: the triangular number of `m` is `m` more than
  that of `m - 1`.
* `Nat.strictMono_mul_succ_div_two`: `m ↦ m (m + 1) / 2` is strictly increasing.
-/

public section

namespace Nat

/-- The triangular number `m (m + 1) / 2` is the sum of `m` and `m (m - 1) / 2`. This is
`Nat.triangle_succ` without the shift of `m`. -/
theorem mul_succ_div_two_eq_add_mul_sub_one_div_two (m : ℕ) :
    m * (m + 1) / 2 = m + m * (m - 1) / 2 := by
  simpa [Nat.mul_comm, Nat.add_comm] using Nat.triangle_succ m

/-- The triangular numbers `m (m + 1) / 2` are strictly increasing. -/
theorem strictMono_mul_succ_div_two : StrictMono fun m : ℕ ↦ m * (m + 1) / 2 := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have h := mul_succ_div_two_eq_add_mul_sub_one_div_two (m + 1)
  rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m] at h
  omega

end Nat
