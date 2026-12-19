/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Joint cutoffs for eventually zero families

A family that vanishes above one outer cutoff and eventually vanishes along every row has a
single cutoff outside whose square it vanishes.
-/

public section

namespace TauCeti

/-- Combine an outer cutoff and rowwise cutoffs into one cutoff for a two-parameter family. -/
theorem exists_joint_nat_cutoff_of_eventually_zero {X : Type*} [Zero X]
    (f : ℕ → ℕ → X) {K : ℕ}
    (hK : ∀ j, K ≤ j → ∀ i, f j i = 0)
    (hrow : ∀ j, ∃ P : ℕ, ∀ i, P ≤ i → f j i = 0) :
    ∃ N : ℕ, ∀ j i : ℕ, N ≤ j ∨ N ≤ i → f j i = 0 := by
  classical
  choose P hP using hrow
  refine ⟨max K ((Finset.range K).sup P), ?_⟩
  intro j i hji
  by_cases hj : j < K
  · have hjP : P j ≤ (Finset.range K).sup P :=
      Finset.le_sup (f := P) (Finset.mem_range.mpr hj)
    have hi : P j ≤ i := by
      rcases hji with hj' | hi
      · have := le_max_left K ((Finset.range K).sup P)
        omega
      · exact le_trans hjP (le_trans (le_max_right _ _) hi)
    exact hP j i hi
  · exact hK j (le_of_not_gt hj) i

end TauCeti
