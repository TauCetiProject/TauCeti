/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Partial sums of a sequence of natural numbers with infinitely many nonzero terms

If infinitely many terms of a sequence `d : ℕ → ℕ` are nonzero, its partial sums
`∑ i ∈ range j, d (k + i)` from any index `k` on tend to infinity
(`TauCeti.tendsto_sum_range_add_atTop_of_frequently_ne_zero`). This is how recursions whose
exponents grow only infinitely often, rather than at every step, can still be shown to converge.
-/

public section

open Filter Finset

namespace TauCeti

/-- If infinitely many terms of `d : ℕ → ℕ` are nonzero, the partial sums
`∑ i ∈ range j, d (k + i)` of `d` from any index `k` on tend to infinity. -/
theorem tendsto_sum_range_add_atTop_of_frequently_ne_zero {d : ℕ → ℕ}
    (hd : ∃ᶠ k in atTop, d k ≠ 0) (k : ℕ) :
    Tendsto (fun j => ∑ i ∈ range j, d (k + i)) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun _ _ h => sum_le_sum_of_subset (range_mono h))
    fun n => ?_
  induction n with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨l, hl, hdl⟩ := frequently_atTop.1 hd (k + j)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ l by omega)
    refine ⟨m + 1, ?_⟩
    have : ∑ i ∈ range j, d (k + i) ≤ ∑ i ∈ range m, d (k + i) :=
      sum_le_sum_of_subset (range_subset_range.2 (by omega))
    rw [sum_range_succ]
    omega

end TauCeti
