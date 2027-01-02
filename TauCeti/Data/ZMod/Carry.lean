/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.Nat.Carry

/-!
# Carries in the addition of representatives modulo `n`

The carry of `a b : ZMod n` is `(a.val + b.val) / n`. For `n > 0` the representatives `a.val` and
`b.val` lie in `[0, n)`, and the carry is `1` if their sum is at least `n`, and `0` otherwise. For
`n = 0`, where `a.val` is the absolute value of an integer, all carries are `0`. In both cases the
carry is a `2`-cocycle with values in the natural numbers.

## Main results

* `ZMod.mul_carry_add_val`: for `n > 0` the sum of two representatives is the representative of
  the sum plus `n` times the carry.
* `ZMod.carry_add_carry`: the two ways to associate `a + b + c` produce the same number of carries.
-/

public section

namespace ZMod

variable {n : ℕ}

/-- For `n > 0` the sum of two representatives is the representative of the sum plus `n` times the
carry. -/
theorem mul_carry_add_val [NeZero n] (a b : ZMod n) :
    n * ((a.val + b.val) / n) + (a + b).val = a.val + b.val := by
  rw [val_add, Nat.div_add_mod]

/-- **The carry is a `2`-cocycle**: the two ways to associate `a + b + c` produce the same number of
carries. For `n = 0` there are no carries. -/
theorem carry_add_carry (a b c : ZMod n) :
    (b.val + c.val) / n + (a.val + (b + c).val) / n =
      (a.val + b.val) / n + ((a + b).val + c.val) / n := by
  obtain rfl | _ := eq_zero_or_neZero n
  · simp only [Nat.div_zero]
  rw [val_add, val_add, add_comm a.val (_ % n), Nat.div_add_mod_add_div, Nat.div_add_mod_add_div,
    add_rotate a.val]

end ZMod
