/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Sublevels of invariant functions

For a function `f : X → β` to a preorder that is invariant under an action of `G` on `X`, every
sublevel `{x | f x ≤ a}` is an invariant subset, `SubMulAction.sublevel f hf a`. The sublevels
increase with `a` (`SubMulAction.sublevel_mono`).

## Main definitions

* `SubMulAction.sublevel f hf a`: the sublevel `{x | f x ≤ a}` as a `G`-invariant subset.
-/

public section

namespace SubMulAction

variable {G X β : Type*} [SMul G X] [Preorder β] (f : X → β)
  (hf : ∀ (g : G) (x : X), f (g • x) = f x)

/-- The sublevel `{x | f x ≤ a}` of an invariant function, as an invariant subset. -/
@[expose] def sublevel (a : β) : SubMulAction G X where
  carrier := {x | f x ≤ a}
  smul_mem' g x hx := (hf g x).trans_le hx

@[simp]
theorem mem_sublevel {a : β} {x : X} : x ∈ sublevel f hf a ↔ f x ≤ a :=
  Iff.rfl

@[simp]
theorem coe_sublevel (a : β) : (sublevel f hf a : Set X) = {x | f x ≤ a} :=
  rfl

/-- The sublevels of an invariant function increase with the level. -/
theorem sublevel_mono : Monotone (sublevel f hf) :=
  fun _ _ hab _ hx ↦ le_trans hx hab

end SubMulAction
