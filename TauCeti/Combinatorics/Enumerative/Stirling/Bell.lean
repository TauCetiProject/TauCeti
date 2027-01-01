/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
public import TauCeti.Combinatorics.Enumerative.Stirling.Binomial

/-!
# Bell numbers as row sums of Stirling numbers

Summing the binomial recurrence for Stirling numbers of the second kind over the columns
gives the recurrence for the Bell numbers, so `B(m)` is the row sum `∑_{j ≤ m} S(m, j)`.
Since `S(m, j) = 0` for `j > m` and `S(m, m) = 1`, the row sum truncated after column `n` is
`B(m)` exactly when `m ≤ n` (`Nat.sum_range_stirlingSecond_eq_bell_iff`): every set partition of
an `m`-element set has at most `n` blocks exactly when `m ≤ n`.

In the other direction, the Bell numbers are the image of the constant sequence `1` under the
triangle `(S(n, k))`, so the inverse triangle of signed Stirling numbers of the first kind sends
them back to it: `∑_{k ≤ n} s(n, k) B(k) = 1` for every `n`
(`Nat.sum_signedStirlingFirst_mul_bell`).

## References

* L. Comtet, *Advanced Combinatorics*, §5.4, [4a], p. 210.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Proposition 1.9.1(b), p. 76 (the inversion used for the signed sum).
-/

public section

open Finset

namespace Nat

/-- The `n`-th Bell number is the sum of the second-kind Stirling numbers in row `n`. -/
theorem bell_eq_sum_stirlingSecond (n : ℕ) :
    Nat.bell n = ∑ k ∈ range (n + 1), stirlingSecond n k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      -- Reflect the Bell sum to replace `(n - i).bell` by `i.bell`, and peel off column zero.
      rw [bell_succ, ← range_succ_eq_Iic, ← sum_range_reflect]
      rw [sum_range_succ' _ (n + 1), stirlingSecond_succ_zero, add_zero]
      simp_rw [stirlingSecond_succ_succ_eq_sum_choose]
      rw [sum_comm]
      refine sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have hrow : ∑ k ∈ range (n + 1), stirlingSecond i k = i.bell := by
        rw [ih i (mem_range.mp hi)]
        symm
        exact sum_subset (range_mono (Nat.succ_le_succ hin)) fun k _ hk ↦
          stirlingSecond_eq_zero_of_lt (by simpa using hk)
      simp only [Nat.add_sub_cancel, choose_symm hin, Nat.sub_sub_self hin, ← mul_sum, hrow]

/-- The row sum of the second-kind Stirling numbers truncated after a column `n ≥ m` is still the
Bell number `B(m)`. -/
theorem sum_range_stirlingSecond_eq_bell {m n : ℕ} (h : m ≤ n) :
    ∑ j ∈ range (n + 1), stirlingSecond m j = Nat.bell m := by
  rw [bell_eq_sum_stirlingSecond]
  exact (sum_subset (range_mono (Nat.succ_le_succ h)) fun j _ hj ↦
    stirlingSecond_eq_zero_of_lt (by simpa using hj)).symm

/-- The row sum of the second-kind Stirling numbers truncated after a column `n < m` is less than
the Bell number `B(m)`: it misses `S(m, m) = 1`. -/
theorem sum_range_stirlingSecond_lt_bell {m n : ℕ} (h : n < m) :
    ∑ j ∈ range (n + 1), stirlingSecond m j < Nat.bell m := by
  rw [bell_eq_sum_stirlingSecond]
  exact sum_lt_sum_of_subset (range_mono (by omega)) (i := m) (by simp) (by simpa using h)
    (by rw [stirlingSecond_self]; exact Nat.one_pos) fun _ _ _ ↦ Nat.zero_le _

/-- The row sum of the second-kind Stirling numbers truncated after column `n` is the Bell
number `B(m)` exactly when `m ≤ n`. -/
theorem sum_range_stirlingSecond_eq_bell_iff {m n : ℕ} :
    ∑ j ∈ range (n + 1), stirlingSecond m j = Nat.bell m ↔ m ≤ n :=
  ⟨fun h ↦ not_lt.1 fun hnm ↦ (sum_range_stirlingSecond_lt_bell hnm).ne h,
    sum_range_stirlingSecond_eq_bell⟩

/-- **Stirling inversion of the Bell numbers**: `∑_{k ≤ n} s(n, k) B(k) = 1` for every `n`, where
`s(n, k)` are the signed Stirling numbers of the first kind. It is the inverse of the relation
`B(n) = ∑_{k ≤ n} S(n, k)`. -/
theorem sum_signedStirlingFirst_mul_bell (n : ℕ) :
    ∑ k ∈ range (n + 1), TauCeti.signedStirlingFirst n k * (Nat.bell k : ℤ) = 1 := by
  have h := (TauCeti.forall_eq_sum_stirlingSecond_iff (fun _ ↦ 1) fun m ↦ (Nat.bell m : ℤ)).1
    (fun m ↦ by simp [bell_eq_sum_stirlingSecond]) n
  simpa only [Int.cast_id] using h.symm

end Nat
