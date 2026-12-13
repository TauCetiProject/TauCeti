/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Tail infima and suprema of sequences, and saddle points

In a conditionally complete lattice, the tail infima `⨅ k, u (n + k)` of a sequence `u` bounded
below increase with `n` (`BddBelow.monotone_ciInf_add`), and the tail suprema `⨆ k, u (n + k)` of
a sequence bounded above decrease with `n` (`BddAbove.antitone_ciSup_add`). In a complete lattice
the boundedness hypothesis holds automatically.

A family `f : ι → κ → α` with a saddle value `v`, that is, with `f i j₀ ≤ v` for all `i` and
`v ≤ f i₀ j` for all `j`, has `⨆ i, ⨅ j, f i j = v` when every row is bounded below
(`TauCeti.ciSup_ciInf_eq_of_forall_le_of_forall_le`), and `⨅ j, ⨆ i, f i j = v` when every
column is bounded above (`TauCeti.ciInf_ciSup_eq_of_forall_le_of_forall_le`).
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

namespace TauCeti

variable {ι κ : Type*} {f : ι → κ → α} {i₀ : ι} {j₀ : κ} {v : α}

/-- **Saddle value, max–min form**: if `f i j₀ ≤ v` for all `i` and `v ≤ f i₀ j` for all `j`, and
every `f i` is bounded below, then `⨆ i, ⨅ j, f i j = v`. -/
theorem ciSup_ciInf_eq_of_forall_le_of_forall_le (hf : ∀ i, BddBelow (range (f i)))
    (hle : ∀ i, f i j₀ ≤ v) (hge : ∀ j, v ≤ f i₀ j) : ⨆ i, ⨅ j, f i j = v := by
  have : Nonempty ι := ⟨i₀⟩
  have : Nonempty κ := ⟨j₀⟩
  have h (i : ι) : ⨅ j, f i j ≤ v := (ciInf_le (hf i) j₀).trans (hle i)
  exact le_antisymm (ciSup_le h) (le_ciSup_of_le ⟨v, forall_mem_range.2 h⟩ i₀ (le_ciInf hge))

/-- **Saddle value, min–max form**: if `f i j₀ ≤ v` for all `i` and `v ≤ f i₀ j` for all `j`, and
every `f · j` is bounded above, then `⨅ j, ⨆ i, f i j = v`. -/
theorem ciInf_ciSup_eq_of_forall_le_of_forall_le (hf : ∀ j, BddAbove (range fun i ↦ f i j))
    (hle : ∀ i, f i j₀ ≤ v) (hge : ∀ j, v ≤ f i₀ j) : ⨅ j, ⨆ i, f i j = v := by
  have : Nonempty ι := ⟨i₀⟩
  have : Nonempty κ := ⟨j₀⟩
  have h (j : κ) : v ≤ ⨆ i, f i j := (hge j).trans (le_ciSup (hf j) i₀)
  exact le_antisymm (ciInf_le_of_le ⟨v, forall_mem_range.2 h⟩ j₀ (ciSup_le hle)) (le_ciInf h)

end TauCeti
