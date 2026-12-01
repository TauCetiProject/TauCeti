/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Sqrt

/-!
# Square roots of natural numbers

This file supplements `Mathlib.Data.Nat.Sqrt` with `Nat.le_sqrt_pred_add_one_sq`, bounding any
natural number `n` above by `(Nat.sqrt (n - 1) + 1) ^ 2`.
-/

public section

namespace Nat

/-- Every natural number `n` satisfies `n ≤ (Nat.sqrt (n - 1) + 1) ^ 2` (holding at `n = 0` as
`0 ≤ 1`). -/
theorem le_sqrt_pred_add_one_sq (n : ℕ) : n ≤ (Nat.sqrt (n - 1) + 1) ^ 2 :=
  Nat.le_trans (by omega) (Nat.succ_le_succ_sqrt' (n - 1))

end Nat
