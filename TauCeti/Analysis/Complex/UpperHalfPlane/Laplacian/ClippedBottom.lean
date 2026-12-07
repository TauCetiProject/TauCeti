/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Clipped spectral bottom for the hyperbolic Laplacian

In the spectral application, the set consists of eigenvalues on a congruence quotient
strictly between zero and one quarter, the bottom of the continuous spectrum.
The clipped bottom takes the infimum after adjoining this threshold. When the set has a
least eigenvalue, this is that eigenvalue; when the set is empty, the clipped bottom
is the threshold.

Adjoining the threshold ensures nonemptiness, not boundedness below.
`clippedBottom_le_quarter` bounds the clipped bottom by the threshold, and
`le_clippedBottom_iff` characterizes its lower bounds for `S` bounded below.
-/

namespace Set

/-- The clipped bottom of `S` is the infimum of `S` with `(1 / 4 : ℝ)` adjoined.
Adjoining the threshold ensures nonemptiness, not boundedness below. -/
public noncomputable def clippedBottom (S : Set ℝ) : ℝ :=
  sInf (insert (1 / 4) S)

/-- The defining infimum for `clippedBottom` is taken over the set with the threshold adjoined. -/
public theorem clippedBottom_eq_sInf_insert {S : Set ℝ} :
    S.clippedBottom = sInf (insert (1 / 4) S) := by
  rw [clippedBottom]

/-- With no spectral values, `clippedBottom` is the threshold `1 / 4`. -/
@[simp]
public theorem clippedBottom_empty : (∅ : Set ℝ).clippedBottom = 1 / 4 := by
  simp [clippedBottom_eq_sInf_insert]

/-- The clipped bottom never exceeds the threshold `1 / 4`. -/
public theorem clippedBottom_le_quarter {S : Set ℝ} : S.clippedBottom ≤ 1 / 4 := by
  rw [clippedBottom_eq_sInf_insert]
  by_cases hS : BddBelow (insert (1 / 4 : ℝ) S)
  · exact csInf_le hS (Set.mem_insert _ _)
  · rw [Real.sInf_of_not_bddBelow hS]
    positivity

/-- For a set `S` bounded below, `clippedBottom S` is at most every member of `S`. -/
public theorem clippedBottom_le_of_mem {S : Set ℝ} {a : ℝ} (hS : BddBelow S) (ha : a ∈ S) :
    S.clippedBottom ≤ a := by
  rw [clippedBottom_eq_sInf_insert]
  have hbounded : BddBelow (insert (1 / 4 : ℝ) S) := bddBelow_insert.mpr hS
  have hmem : a ∈ insert (1 / 4 : ℝ) S := Set.mem_insert_of_mem _ ha
  exact csInf_le hbounded hmem

/-- A lower bound for both the threshold and all members of `S` is at most `clippedBottom S`. -/
public theorem le_clippedBottom {S : Set ℝ} {a : ℝ}
    (hthreshold : a ≤ 1 / 4) (hS : ∀ b ∈ S, a ≤ b) : a ≤ S.clippedBottom := by
  rw [clippedBottom_eq_sInf_insert]
  have hlower : ∀ b ∈ insert (1 / 4 : ℝ) S, a ≤ b :=
    Set.forall_mem_insert.mpr ⟨hthreshold, hS⟩
  exact le_csInf (Set.insert_nonempty _ _) hlower

/-- For `S` bounded below, the lower bounds of `clippedBottom S` are exactly
the common lower bounds of the threshold and all members of `S`. -/
@[simp]
public theorem le_clippedBottom_iff {S : Set ℝ} {a : ℝ} (hS : BddBelow S) :
    a ≤ S.clippedBottom ↔ a ≤ 1 / 4 ∧ ∀ b ∈ S, a ≤ b := by
  constructor
  · intro ha
    exact ⟨ha.trans clippedBottom_le_quarter, fun b hb ↦ ha.trans (clippedBottom_le_of_mem hS hb)⟩
  · rintro ⟨hthreshold, hlower⟩
    exact le_clippedBottom hthreshold hlower

end Set
