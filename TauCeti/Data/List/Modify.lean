/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Data.List.ModifyLast

/-!
# Modifying an entry of a list

`List.modify_eq_self` in core leaves a list unchanged when the position is out of range. This file
adds the companion fact that `l.modify j f = l` when `f` fixes the entry at position `j`
(`List.modify_eq_self_of_getElem?`). It also describes how modifying the first or last entry
interacts with appending a suffix or adjoining a single element at the front.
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

/-- `modifyHead` applies `f` to the first entry of the suffix exactly when the prefix is empty. -/
theorem modifyHead_append_cons (f : α → α) (l : List α) (a : α) (r : List α) :
    (l ++ a :: r).modifyHead f = l.modifyHead f ++ (if l = [] then f a else a) :: r := by
  cases l <;> simp [modifyHead_cons]

/-- Modifying the head of a nonempty list commutes with appending on the right. -/
theorem modifyHead_append_of_ne_nil (f : α → α) {l₁ : List α} (h : l₁ ≠ []) (l₂ : List α) :
    (l₁ ++ l₂).modifyHead f = l₁.modifyHead f ++ l₂ := by
  cases l₁ <;> simp_all

/-- Modifying the last entry of an empty list leaves it empty. -/
@[simp] theorem modifyLast_nil (f : α → α) : ([] : List α).modifyLast f = [] := by
  rfl

/-- `modifyLast` applies `f` to the head exactly when the tail is empty. -/
theorem modifyLast_cons (f : α → α) (a : α) (r : List α) :
    (a :: r).modifyLast f = (if r = [] then f a else a) :: r.modifyLast f := by
  cases r with
  | nil => simpa using modifyLast_concat f a []
  | cons b r => simpa using modifyLast_append_of_right_ne_nil f [a] (b :: r) (cons_ne_nil _ _)

end List
