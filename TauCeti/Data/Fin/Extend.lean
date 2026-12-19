/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic

/-!
# Extension of a function on `Fin n` along `Fin.val`

A function `f : Fin n → α` extends along `Fin.val : Fin n → ℕ` with a fallback `g : ℕ → α`. Inside
the range the extension is `f` (Mathlib's `Function.Injective.extend_apply` with
`Fin.val_injective`). This file gives the value outside the range.

## Main statements

* `Fin.extend_val_apply_of_le`: for `n ≤ y`, `Function.extend Fin.val f g y = g y`.
-/

public section

namespace Fin

/-- At a natural number `y` with `n ≤ y`, outside the range of `Fin.val`, the extension of
`f : Fin n → α` along `Fin.val` takes the value `g y` of the fallback function. -/
@[simp]
theorem extend_val_apply_of_le {α : Sort*} {n : ℕ} (f : Fin n → α) (g : ℕ → α) {y : ℕ}
    (h : n ≤ y) : Function.extend Fin.val f g y = g y :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ by
    rw [← ha] at h
    exact absurd a.isLt (Nat.not_lt.2 h)

end Fin
