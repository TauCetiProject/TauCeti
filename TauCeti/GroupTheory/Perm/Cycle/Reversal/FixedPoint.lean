/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Cycle.Reversal

/-!
# Two involutions reverse the cycle of a fixed point

For involutions `f` and `g`, conjugating `f * g` by either factor inverts it
(`Function.Involutive.semiconj_mul` for `g`, `Function.Involutive.semiconj_mul_left` for `f`).
When `x` is a fixed point of `f`, this makes `f` the reflection of the cycle of `x` under `f * g`
about `x`, and `g` the reflection about the midpoint of the step from `(f * g)⁻¹ x = g x` to
`x`.

## Main results

* `Function.Involutive.semiconj_mul_left`: conjugating `f * g` by `f` inverts it.
* `Function.Involutive.apply_zpow_mul_apply_of_apply_eq_self`: `f` sends
  `(f * g) ^ i` applied to `x` to `(f * g) ^ (-i)` applied to `x`.
* `Function.Involutive.apply_zpow_mul_apply_of_apply_eq_self'`: `g` sends
  `(f * g) ^ i` applied to `x` to `(f * g) ^ (-i - 1)` applied to `x`.
-/

public section

open Equiv Equiv.Perm

namespace Function.Involutive

variable {α : Type*} {f g : Perm α} {x : α}

/-- Conjugating the product of two involutions by its first factor inverts it. This is the
companion of `Function.Involutive.semiconj_mul`, which conjugates by the second factor. -/
theorem semiconj_mul_left (hf : Involutive f) (hg : Involutive g) :
    Semiconj f ⇑(f * g) ⇑(f * g)⁻¹ := fun z ↦ by
  rw [Perm.inv_def, Equiv.eq_symm_apply, mul_apply, mul_apply, hf (g z), hg z]

/-- The involution `f` reverses the orbit under `f * g` of a fixed point of `f`. -/
theorem apply_zpow_mul_apply_of_apply_eq_self (hf : Involutive f) (hg : Involutive g)
    (hx : f x = x) (i : ℤ) : f (((f * g) ^ i) x) = ((f * g) ^ (-i)) x := by
  rw [(hf.semiconj_mul_left hg).perm_zpow_right i x, hx, inv_zpow, zpow_neg]

/-- The involution `g` reverses the orbit under `f * g` of a fixed point of `f`, shifted by one
step. -/
theorem apply_zpow_mul_apply_of_apply_eq_self' (hf : Involutive f) (hg : Involutive g)
    (hx : f x = x) (i : ℤ) : g (((f * g) ^ i) x) = ((f * g) ^ (-i - 1)) x := by
  have hgz (z : α) : g z = (f * g)⁻¹ (f z) := by
    rw [Perm.inv_def, Equiv.eq_symm_apply, mul_apply, hg]
  rw [hgz, hf.apply_zpow_mul_apply_of_apply_eq_self hg hx, ← mul_apply, ← zpow_neg_one,
    ← zpow_add, neg_add_eq_sub]

end Function.Involutive
