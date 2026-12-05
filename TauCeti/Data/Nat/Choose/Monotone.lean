/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# Monotonicity of `C(a + b, a)` in both arguments

Mathlib's `Nat.choose_le_choose` says that `C(n, k)` grows with `n`. This file records that
`C(a + b, a)` grows with both `a` and `b`.

## Main results

* `Nat.choose_add_le_choose_add`: `C(a + b, a) ≤ C(c + d, c)` for `a ≤ c` and `b ≤ d`.
-/

public section

namespace Nat

/-- `C(a + b, a)` is monotone in both `a` and `b`. -/
theorem choose_add_le_choose_add {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    (a + b).choose a ≤ (c + d).choose c :=
  calc (a + b).choose a ≤ (a + d).choose a := choose_le_choose a (Nat.add_le_add_left hbd a)
    _ = (a + d).choose d := choose_symm_add
    _ ≤ (c + d).choose d := choose_le_choose d (Nat.add_le_add_right hac d)
    _ = (c + d).choose c := choose_symm_add.symm

end Nat
