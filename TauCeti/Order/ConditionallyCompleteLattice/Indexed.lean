/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Tail infima and suprema of sequences

In a conditionally complete lattice, the tail infima `⨅ k, u (n + k)` of a sequence `u` bounded
below increase with `n` (`BddBelow.monotone_ciInf_add`), and the tail suprema `⨆ k, u (n + k)` of
a sequence bounded above decrease with `n` (`BddAbove.antitone_ciSup_add`). In a complete lattice
the boundedness hypothesis holds automatically.
-/

public section

open Set

variable {α : Type*} [ConditionallyCompleteLattice α] {u : ℕ → α}

/-- The tail infima `⨅ k, u (n + k)` of a sequence bounded below increase with `n`. -/
theorem BddBelow.monotone_ciInf_add (hu : BddBelow (range u)) :
    Monotone fun n ↦ ⨅ k, u (n + k) := fun m n hmn ↦
  le_ciInf fun k ↦ (ciInf_le (hu.mono (range_comp_subset_range (m + ·) u)) (n - m + k)).trans_eq
    (congrArg u (show m + (n - m + k) = n + k by omega))

/-- The tail suprema `⨆ k, u (n + k)` of a sequence bounded above decrease with `n`. -/
theorem BddAbove.antitone_ciSup_add (hu : BddAbove (range u)) :
    Antitone fun n ↦ ⨆ k, u (n + k) := fun m n hmn ↦
  ciSup_le fun k ↦ (le_ciSup (hu.mono (range_comp_subset_range (m + ·) u)) (n - m + k)).trans_eq'
    (congrArg u (show m + (n - m + k) = n + k by omega))
