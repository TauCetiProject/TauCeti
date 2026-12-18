/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic

/-!
# Extending functions on `Fin t` along `Fin.val`

A function on `Fin t` is often the restriction `fun s : Fin t ↦ f s` of a function `f` on `ℕ`,
for instance the history of a sequence before time `t`. Extending it back to `ℕ` along `Fin.val`
with a fallback `g` recovers `f` below `t`.

## Main results

* `Fin.extend_val_apply_of_lt`: the extension of `fun s : Fin t ↦ f s` along `Fin.val` agrees
  with `f` at every `s < t`, whatever the fallback.
-/

public section

namespace Fin

/-- Extending the restriction `fun s : Fin t ↦ f s` of `f : ℕ → α` along `Fin.val`, with any
fallback `g`, recovers `f s` at every `s < t`. -/
theorem extend_val_apply_of_lt {α : Sort*} (f g : ℕ → α) {s t : ℕ} (hs : s < t) :
    Function.extend Fin.val (fun s : Fin t ↦ f s) g s = f s :=
  Fin.val_injective.extend_apply (fun s : Fin t ↦ f s) g ⟨s, hs⟩

end Fin
