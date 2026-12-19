/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic

/-!
# Extending functions on `Fin t` along `Fin.val`

A function `f : Fin n → α` extends along `Fin.val : Fin n → ℕ` with a fallback `g : ℕ → α`. Inside
the range the extension is `f` (Mathlib's `Function.Injective.extend_apply` with
`Fin.val_injective`); outside the range it is `g`.

A function on `Fin t` is often the restriction `fun s : Fin t ↦ f s` of a function `f` on `ℕ`,
for instance the history of a sequence before time `t`. Extending it back to `ℕ` along `Fin.val`
with a fallback `g` recovers `f` below `t`.

## Main results

* `Fin.extend_val_apply_of_lt`: the extension of `fun s : Fin t ↦ f s` along `Fin.val` agrees
  with `f` at every `s < t`, whatever the fallback.
* `Fin.extend_val_apply_of_le`: for `n ≤ y`, `Function.extend Fin.val f g y = g y`.
-/

public section

namespace Fin

/-- Extending the restriction `fun s : Fin t ↦ f s` of `f : ℕ → α` along `Fin.val`, with any
fallback `g`, recovers `f s` at every `s < t`. -/
theorem extend_val_apply_of_lt {α : Sort*} (f g : ℕ → α) {s t : ℕ} (hs : s < t) :
    Function.extend Fin.val (fun s : Fin t ↦ f s) g s = f s :=
  Fin.val_injective.extend_apply (fun s : Fin t ↦ f s) g ⟨s, hs⟩

/-- At a natural number `y` with `n ≤ y`, outside the range of `Fin.val`, the extension of
`f : Fin n → α` along `Fin.val` takes the value `g y` of the fallback function. -/
@[simp]
theorem extend_val_apply_of_le {α : Sort*} {n : ℕ} (f : Fin n → α) (g : ℕ → α) {y : ℕ}
    (h : n ≤ y) : Function.extend Fin.val f g y = g y :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ by
    rw [← ha] at h
    exact absurd a.isLt (Nat.not_lt.2 h)

end Fin
