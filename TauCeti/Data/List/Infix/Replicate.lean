/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Two consecutive entries of a constant list
-/

public section

namespace List

variable {α : Type*}

/-- Expose two consecutive entries of a constant list at any valid starting position. -/
theorem replicate_eq_replicate_append_cons_cons (x : α) (n : ℕ) (i : Fin (n + 1)) :
    replicate (n + 2) x = replicate i.val x ++ x :: x :: replicate (n - i.val) x := by
  rw [← replicate_succ, ← replicate_succ, ← replicate_add]
  congr 1
  omega

end List
