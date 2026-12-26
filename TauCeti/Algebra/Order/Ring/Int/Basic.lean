/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Absolute values of integers one step apart

For an integer `k`, the absolute values of its neighbours `k + 1` and `k - 1` average to `|k|`,
except at `k = 0`, where they average to `1`: `|k + 1| + |k - 1| = 2|k| + 2[k = 0]`. This is
the one-step identity of the simple random walk: adding a fair sign to a walk at `k` raises the
average of its absolute value by `1` exactly when `k = 0`.

## Main statements

* `Int.abs_add_one_add_abs_sub_one`: `|k + 1| + |k - 1| = 2|k| + 2[k = 0]`.
* `Int.mul_abs_le_abs_add_mul_two_mul`: if `|k| ≤ N`, then `N |l| ≤ |k + l (2N)|`.
* `Int.le_abs_add_mul_two_mul_of_ne_zero`: if `|k| ≤ N` and `l ≠ 0`, then `N ≤ |k + l (2N)|`.
-/

public section

namespace Int

/-- For an integer `k`, `|k + 1| + |k - 1| = 2|k| + 2[k = 0]`. -/
theorem abs_add_one_add_abs_sub_one (k : ℤ) :
    |k + 1| + |k - 1| = 2 * |k| + 2 * if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · rcases lt_or_gt_of_ne hk with h | h
    · rw [abs_of_nonpos (by omega), abs_of_neg (by omega), abs_of_neg h]
      ring
    · rw [abs_of_pos (by omega), abs_of_nonneg (by omega), abs_of_pos h]
      ring

/-- If `|k| ≤ N`, the distance from zero of the residue-class element `k + l * (2N)`
is at least `N * |l|`. -/
theorem mul_abs_le_abs_add_mul_two_mul {N k : ℤ} (hk : |k| ≤ N) (l : ℤ) :
    N * |l| ≤ |k + l * (2 * N)| := by
  have hN := (abs_nonneg k).trans hk
  by_cases hl : l = 0
  · simp [hl, abs_nonneg]
  have h := abs_sub_abs_le_abs_sub (l * (2 * N)) (-k)
  rw [sub_neg_eq_add, add_comm _ k, abs_neg, abs_mul, abs_of_nonneg (by omega : 0 ≤ 2 * N)] at h
  have hle : |k| ≤ N * |l| :=
    hk.trans (le_mul_of_one_le_right hN (Int.one_le_abs hl))
  have hmul : |l| * (2 * N) = 2 * (N * |l|) := by ring
  omega

/-- If `|k| ≤ N` and `l ≠ 0`, the residue-class element `k + l * (2N)` has absolute value at
least `N`. -/
theorem le_abs_add_mul_two_mul_of_ne_zero {N k : ℤ} (hk : |k| ≤ N) {l : ℤ} (hl : l ≠ 0) :
    N ≤ |k + l * (2 * N)| :=
  (le_mul_of_one_le_right ((abs_nonneg k).trans hk) (Int.one_le_abs hl)).trans
    (mul_abs_le_abs_add_mul_two_mul hk l)

end Int
