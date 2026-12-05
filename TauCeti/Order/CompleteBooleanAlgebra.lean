/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Frames

This file adds facts about frames that are not in Mathlib.

## Main declarations

* `TauCeti.le_iSup_inf_of_le_iSup`: in a frame, an element below the supremum of a family lies
  below the supremum of its meets with the members of the family.
-/

public section

namespace TauCeti

/-- In a frame, an element `a ≤ ⨆ k, f k` lies below the supremum of its meets `a ⊓ f k` with the
members of `f`. For opens of a space: an open inside the union of a family is covered by its
intersections with the members of the family. -/
theorem le_iSup_inf_of_le_iSup {α : Type*} {ι : Sort*} [Order.Frame α] {a : α} {f : ι → α}
    (h : a ≤ ⨆ k, f k) : a ≤ ⨆ k, a ⊓ f k :=
  (le_inf le_rfl h).trans (inf_iSup_eq a f).le

end TauCeti
