/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Left fold with the unread suffix

Each folding step receives the remaining list as well as the current element.
-/

public section

namespace List

/-- A left fold in which each update sees the unread suffix following the current letter. -/
def foldlSuffix {α β : Type*} (f : α → β → List β → α) (a : α) : List β → α
  | [] => a
  | b :: bs => foldlSuffix f (f a b bs) bs

@[simp]
theorem foldlSuffix_nil {α β : Type*} (f : α → β → List β → α) (a : α) :
    foldlSuffix f a [] = a := by rfl

@[simp]
theorem foldlSuffix_cons {α β : Type*} (f : α → β → List β → α) (a : α) (b : β) (bs : List β) :
    foldlSuffix f a (b :: bs) = foldlSuffix f (f a b bs) bs := by rfl

/-- Ignoring the unread suffix gives the ordinary left fold. -/
theorem foldlSuffix_eq_foldl {α β : Type*} (f : α → β → α) (a : α) (bs : List β) :
    foldlSuffix (fun a b _ => f a b) a bs = bs.foldl f a := by
  induction bs generalizing a <;> simp [*]

end List
