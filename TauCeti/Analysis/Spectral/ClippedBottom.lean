/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Clipped spectral bottom

The clipped bottom `clippedBottom` adjoins the threshold `(1 / 4 : ℝ)` before taking `sInf`.
Adjoining the threshold ensures that the set whose infimum is taken is nonempty, even
when there are no spectral values; it does not ensure that the set is bounded below.
For a set `S` bounded below, `clippedBottom S` is at most every member of `S`.
Any common lower bound for the threshold and every member of `S` is at most
`clippedBottom S`.
-/

namespace TauCeti

/-- The clipped bottom of `S` is the infimum of `S` with `(1 / 4 : ℝ)` adjoined.
Adjoining the threshold ensures nonemptiness, not boundedness below. -/
public noncomputable def clippedBottom (S : Set ℝ) : ℝ :=
  sInf (insert (1 / 4) S)

/-- The defining infimum for `clippedBottom` is taken over the set with the threshold adjoined. -/
@[simp]
public theorem clippedBottom_eq_sInf_insert {S : Set ℝ} :
    clippedBottom S = sInf (insert (1 / 4) S) := by
  rw [clippedBottom]

/-- For a set `S` bounded below, `clippedBottom S` is at most every member of `S`. -/
public theorem clippedBottom_le_of_mem {S : Set ℝ} {a : ℝ} (hS : BddBelow S) (ha : a ∈ S) :
    clippedBottom S ≤ a := by
  rw [clippedBottom_eq_sInf_insert]
  have hbounded : BddBelow (insert (1 / 4 : ℝ) S) := bddBelow_insert.mpr hS
  have hmem : a ∈ insert (1 / 4 : ℝ) S := Set.mem_insert_of_mem _ ha
  exact csInf_le hbounded hmem

/-- A lower bound for both the threshold and all members of `S` is at most `clippedBottom S`. -/
public theorem le_clippedBottom_of_le_threshold_and_forall_le {S : Set ℝ} {a : ℝ}
    (hthreshold : a ≤ 1 / 4) (hS : ∀ b ∈ S, a ≤ b) : a ≤ clippedBottom S := by
  rw [clippedBottom_eq_sInf_insert]
  have hlower : ∀ b ∈ insert (1 / 4 : ℝ) S, a ≤ b :=
    Set.forall_mem_insert.mpr ⟨hthreshold, hS⟩
  exact le_csInf (Set.insert_nonempty _ _) hlower

end TauCeti
