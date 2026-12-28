/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sections

/-!
# Sections of a constant list of lists

The sections of `n` copies of a list `l` are the lists of length `n` with entries in `l`. This
enumerates the tuples of a given length over a finite list of choices. In particular,
`List.allBoolLists n` enumerates all Boolean lists of length `n`.
-/

public section

namespace List

variable {α : Type*}

/-- The sections of `n` copies of `l` are the lists of length `n` all of whose entries lie
in `l`. -/
theorem mem_sections_replicate {l f : List α} {n : ℕ} :
    f ∈ (replicate n l).sections ↔ f.length = n ∧ ∀ a ∈ f, a ∈ l := by
  rw [mem_sections]
  induction n generalizing f with
  | zero => cases f <;> simp
  | succ n ih => cases f <;> simp [replicate_succ, ih, and_left_comm]

/-- All Boolean lists of length `n`, enumerated via `List.sections`. -/
def allBoolLists (n : ℕ) : List (List Bool) :=
  (replicate n [false, true]).sections

/-- Unfolding lemma for `List.allBoolLists`. -/
theorem allBoolLists_def (n : ℕ) :
    allBoolLists n = (replicate n [false, true]).sections := by
  rw [allBoolLists]

/-- A Boolean list belongs to `List.allBoolLists n` if and only if its length is `n`. -/
@[simp]
theorem mem_allBoolLists {n : ℕ} {l : List Bool} :
    l ∈ allBoolLists n ↔ l.length = n := by
  simp [allBoolLists, mem_sections_replicate]

end List
