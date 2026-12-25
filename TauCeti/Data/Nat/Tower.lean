/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Monotone.Basic

/-!
# Towers of twos

The tower `Nat.tower c h = 2 ^ 2 ^ ⋯ ^ 2 ^ h`, with `c` twos, is the value of the `c`-th iterate of
`n ↦ 2 ^ n` at `h`. It is the bound on the height of a cut-free derivation that syntactic cut
elimination gives for a derivation of height `h` and cut rank `c`.

## Main definitions

* `Nat.tower`: the tower of `c` twos topped by `h`.

## Main results

* `Nat.tower_succ'`: `tower (c + 1) h = tower c (2 ^ h)`, adding a two at the top of the tower.
* `Nat.strictMono_tower`: `tower c` is strictly increasing.
* `Nat.two_pow_mul_tower_le`: raising the top by `t` absorbs a factor of `2 ^ t`.
-/

public section

namespace Nat

/-- The tower of twos `tower c h = 2 ^ 2 ^ ⋯ ^ 2 ^ h`, with `c` twos and `h` on top, defined by
`tower 0 h = h` and `tower (c + 1) h = 2 ^ tower c h`. -/
def tower : ℕ → ℕ → ℕ
  | 0, h => h
  | c + 1, h => 2 ^ tower c h

@[simp]
theorem tower_zero (h : ℕ) : tower 0 h = h :=
  (rfl)

@[simp]
theorem tower_succ (c h : ℕ) : tower (c + 1) h = 2 ^ tower c h :=
  (rfl)

/-- A tower of `c + 1` twos topped by `h` is a tower of `c` twos topped by `2 ^ h`. -/
theorem tower_succ' (c h : ℕ) : tower (c + 1) h = tower c (2 ^ h) := by
  induction c with
  | zero => simp
  | succ c ih => rw [tower_succ, ih, tower_succ]

/-- A tower of a fixed number of twos is strictly increasing in its top. -/
theorem strictMono_tower (c : ℕ) : StrictMono (tower c) := by
  induction c with
  | zero => exact fun _ _ hab => hab
  | succ c ih =>
    intro a b hab
    rw [tower_succ, tower_succ]
    exact Nat.pow_lt_pow_right (by decide) (ih hab)

/-- A tower of a fixed number of twos is monotone in its top. -/
theorem monotone_tower (c : ℕ) : Monotone (tower c) :=
  (strictMono_tower c).monotone

/-- Raising the top of a nonempty tower by `t` absorbs a factor of `2 ^ t`.

Statement from `Growth.two_pow_mul_tower_le` in Luke Sernau's `abc-lean`,
`src/Lib/Growth/Ackermann.lean` at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`. -/
theorem two_pow_mul_tower_le (k y t : ℕ) :
    2 ^ t * tower (k + 1) y ≤ tower (k + 1) (y + t) := by
  rw [tower_succ, tower_succ, ← Nat.pow_add, Nat.add_comm y t]
  exact Nat.pow_le_pow_right Nat.two_pos ((strictMono_tower k).add_le_nat t y)

end Nat
