/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Modifying an entry of a list

`List.modify_eq_self` in core leaves a list unchanged when the position is out of range. This file
adds the companion fact that `l.modify j f = l` when `f` fixes the entry at position `j`
(`List.modify_eq_self_of_getElem?`).
-/

public section

namespace List

variable {α : Type*}

/-- Modifying a list at position `j` by a function that fixes the entry there (if any) does not
change the list. -/
theorem modify_eq_self_of_getElem? {l : List α} {j : ℕ} {f : α → α}
    (h : ∀ x, l[j]? = some x → f x = x) : l.modify j f = l := by
  refine ext_getElem? fun k ↦ ?_
  rw [getElem?_modify]
  by_cases hk : j = k
  · subst hk
    cases hx : l[j]? with
    | none => rfl
    | some x => simp [h x hx]
  · simp [hk]

end List
