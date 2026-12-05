/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Ostrowski.Basic

/-!
# Bounding the cost of Ostrowski digits

For an admissible Ostrowski digit string supported through position `n`, the sum of `b k + 1`
over its nonzero digits is bounded by the sum of the first `n + 1` partial quotients.
This converts discrepancy estimates in terms of the digits of an orbit length into estimates
in terms of the continued fraction of the rotation.

A nonmaximal digit pays for its extra `1` from its own partial quotient. A maximal digit
forces the preceding digit to vanish, so the preceding partial quotient pays for the extra `1`.
The strict bound on the initial digit handles the left endpoint.

## References

* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM, 1992,
  Theorem 3.3, pp. 26–27, second bound.
-/

public section

namespace TauCeti

open Finset

/-- The cost of the nonzero Ostrowski digits is at most the sum of the partial quotients
through the last allowed position. -/
theorem IsOstrowskiRep.sum_support_le_sum_partQuot {ξ : ℝ} {b : ℕ →₀ ℕ}
    (hb : IsOstrowskiRep ξ b) (hξ : Irrational ξ) {n : ℕ}
    (hs : b.support ⊆ range (n + 1)) :
    ∑ k ∈ b.support, (b k + 1) ≤ ∑ k ∈ range (n + 1), ξ.partQuot k := by
  have hprefix (m : ℕ) :
      ∑ k ∈ range m, (if b k = 0 then 0 else b k + 1) ≤
        ∑ k ∈ range m, ξ.partQuot k := by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one =>
      have hzero := hb.apply_zero_lt (hξ.not_of_terminatedAt 0)
      simp only [sum_range_one]
      split_ifs <;> omega
    | more k ih₀ ih₁ =>
      have hle := hb.apply_succ_le (hξ.not_of_terminatedAt (k + 1))
      simp only [sum_range_succ (n := k + 1)]
      by_cases hmax : b (k + 1) = ξ.partQuot (k + 1)
      · have hprev := hb.apply_eq_zero_of_succ_eq (hξ.not_of_terminatedAt (k + 1)) hmax
        have hpos := ξ.one_le_partQuot (hξ.not_of_terminatedAt k)
        simp only [sum_range_succ (n := k), hprev, ite_true, add_zero]
        split_ifs <;> omega
      · split_ifs <;> omega
  have heq : ∑ k ∈ b.support, (b k + 1) =
      ∑ k ∈ range (n + 1), (if b k = 0 then 0 else b k + 1) := by
    rw [← sum_subset hs]
    · apply sum_congr rfl
      intro k hk
      simp [Finsupp.mem_support_iff.mp hk]
    · intro k _ hk
      simp [Finsupp.notMem_support_iff.mp hk]
  rw [heq]
  exact hprefix (n + 1)

end TauCeti
