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

* `Nat.strictMono_mul_succ_div_two`: `m ↦ m (m + 1) / 2` is strictly increasing. The step uses
  Mathlib's `Nat.triangle_succ`.
-/

public section

namespace Nat

/-- The triangular numbers `m (m + 1) / 2` are strictly increasing. -/
theorem strictMono_mul_succ_div_two : StrictMono fun m : ℕ ↦ m * (m + 1) / 2 := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  -- `(m + 2) (m + 1) / 2 = (m + 1) m / 2 + (m + 1)`
  have h := Nat.triangle_succ (m + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.mul_comm m (m + 1), Nat.mul_comm (m + 1) (m + 1 + 1)]
  omega

end Nat
