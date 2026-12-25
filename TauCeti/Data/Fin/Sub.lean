/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Differences in the cyclic group `Fin n`

In the cyclic group `Fin n`, the value of `j - i` is the number of steps `+ 1` that lead from `i`
to `j`. This file records how it changes when `i` takes one step.

## Main results

* `Fin.val_sub_add_one`: a step of `i` towards some `j ≠ i` lowers the number of steps by one.
* `Fin.val_sub_add_one_self`: from `i + 1` it takes `n - 1` steps to return to `i`.
-/

public section

namespace Fin

variable {n : ℕ} [NeZero n]

/-- In the cyclic group `Fin n`, it takes `n - 1` steps from `i + 1` to return to `i`. -/
theorem val_sub_add_one_self (i : Fin n) : (i - (i + 1)).val + 1 = n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [sub_add_cancel_left, coe_neg_one]

/-- In the cyclic group `Fin n`, there is one step less from `i + 1` to `j` than from `i` to `j`,
for `j ≠ i`. -/
theorem val_sub_add_one {i j : Fin n} (h : i ≠ j) : (j - (i + 1)).val + 1 = (j - i).val := by
  have h0 : j - i ≠ 0 := sub_ne_zero.2 h.symm
  rw [← sub_sub, val_sub_one_of_ne_zero h0]
  exact Nat.sub_add_cancel (pos_iff_ne_zero.2 h0)

end Fin
