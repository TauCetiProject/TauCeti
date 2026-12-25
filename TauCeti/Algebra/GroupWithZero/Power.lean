/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Basic

import Mathlib.Tactic.Ring

/-!
# Products of integer and natural powers in a group with zero

For a nonzero element `t` of a group with zero, the powers `t ^ (a * (b + 1))` and
`t ^ (b * (a + 1))` with `a b : ℕ` differ by the factor `t ^ (a - b)`, with `a - b` computed in `ℤ`.

## Main results

* `TauCeti.zpow_sub_mul_pow_mul_add_one`: `t ^ (a - b) * t ^ (b * (a + 1)) = t ^ (a * (b + 1))` for
  `t ≠ 0`.
-/

public section

namespace TauCeti

/-- In a group with zero, `t ^ (a - b) * t ^ (b * (a + 1)) = t ^ (a * (b + 1))` for `t ≠ 0` and
natural numbers `a` and `b`, where `a - b` is an integer. -/
theorem zpow_sub_mul_pow_mul_add_one {G₀ : Type*} [GroupWithZero G₀] {t : G₀} (ht : t ≠ 0)
    (a b : ℕ) : t ^ ((a : ℤ) - b) * t ^ (b * (a + 1)) = t ^ (a * (b + 1)) := by
  rw [← zpow_natCast t (b * (a + 1)), ← zpow_natCast t (a * (b + 1)), ← zpow_add₀ ht]
  exact congrArg (t ^ ·) (by push_cast; ring)

end TauCeti
