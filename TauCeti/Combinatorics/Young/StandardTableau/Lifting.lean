/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RowStandardTableau.Dominance

/-!
# Lifting dominance through an adjacent exchange

When exchanging two consecutive labels raises a standard tableau, the upper set of the
original tableau is stable under the same exchange wherever it is defined. This controls
both terms of a seminormal generator when descending from the row-reading tableau.
-/

public section

namespace TauCeti.StandardYoungTableau

open YoungTableau

/-- If exchanging consecutive labels raises `S`, then any standard tableau whose exchange
dominates `S` already dominates `S`. -/
theorem le_of_le_swap {μ : YoungDiagram} {S U : StandardYoungTableau μ}
    {k : ℕ} {hk : k + 1 < μ.card} {hS hU}
    (hs : S < S.swap k hk hS) (hu : S ≤ U.swap k hk hU) : S ≤ U := by
  rw [lt_swap_iff] at hs
  rw [le_iff_tabloidDominates, tabloidDominates_iff, toTableau_swap] at hu
  rw [le_iff_tabloidDominates, tabloidDominates_iff]
  intro m i
  have h (r : ℕ) (hr : r ≠ k + 1) :
      rowCount S.toTableau r i ≤ rowCount U.toTableau r i := by
    simpa only [rowCount_relabel_swap_of_ne _ hk hr] using hu r i
  by_cases hm : m = k + 1
  · subst m
    -- If the smaller label contributes to the count in S, both labels contribute.
    have h₀ := h k (by omega)
    have h₂ := h (k + 2) (by omega)
    have step (T : YoungTableau μ) := rowCount_succ T ⟨k, by omega⟩ i
    have next (T : YoungTableau μ) := rowCount_succ T ⟨k + 1, hk⟩ i
    simp only at step next
    rw [next, next, step, step] at h₂
    rw [step, step]
    split_ifs at * <;> omega
  · exact h m hm

end TauCeti.StandardYoungTableau
