/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# The sum of an arithmetic progression of natural numbers

## Main results

* `Nat.sum_range_add_mul_succ_mul_two`: twice the sum of the terms `n + c (i + 1)` over `i < m` is
  `2 m n + c m (m + 1)`.
-/

public section

namespace Nat

open Finset

/-- Twice the sum of the arithmetic progression `n + c (i + 1)` over `i < m` is
`2 m n + c m (m + 1)`. -/
theorem sum_range_add_mul_succ_mul_two (n c m : ℕ) :
    (∑ i ∈ range m, (n + c * (i + 1))) * 2 = 2 * m * n + c * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, add_mul, ih]
    ring

end Nat
