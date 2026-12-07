/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic bounds for prime-power divisors

A log-weighted subtotal of prime multiplicities of a natural number is at most its logarithm.
If `∏ p ∈ P, p ^ e p` divides a nonzero integer `z`, then the divisor is at most `|z|`, and taking
logarithms gives `∑ p ∈ P, e p * log p ≤ log |z|`.

## Main results

* `Nat.sum_factorization_mul_log_le_log`: the log-weighted sum of prime multiplicities on any
  finite set is at most `log n`.
* `Int.sum_mul_log_le_log_abs`: `∑ p ∈ P, e p * log p ≤ log |z|` when `∏ p ∈ P, p ^ e p ∣ z ≠ 0`.
-/

public section

/-- The log-weighted sum of prime multiplicities of `n` on any finite set is at most `log n`.
This extends `New.Selmer.sum_padicValNat_mul_log_le` (with the upper bound specialized to `n`)
in [lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L63-L76)
to sets that include nonprime indices. -/
theorem Nat.sum_factorization_mul_log_le_log (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum]
  calc
    _ = ∑ p ∈ S ∩ n.factorization.support, (n.factorization p : ℝ) * Real.log p := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro p hp hp'
      have h : p ∉ n.factorization.support := fun h ↦ hp' (Finset.mem_inter.mpr ⟨hp, h⟩)
      simp [Finsupp.notMem_support_iff.mp h]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))

/-- If `∏ p ∈ P, p ^ e p` divides a nonzero integer `z`, then `∑ p ∈ P, e p * log p ≤ log |z|`. -/
theorem Int.sum_mul_log_le_log_abs {P : Finset ℕ} (e : ℕ → ℕ) {z : ℤ} (hz : z ≠ 0)
    (h : ∏ p ∈ P, (p : ℤ) ^ e p ∣ z) :
    ∑ p ∈ P, (e p : ℝ) * Real.log p ≤ Real.log |(z : ℝ)| := by
  have hd : ∏ p ∈ P, (p : ℤ) ^ e p ≠ 0 := ne_zero_of_dvd_ne_zero hz h
  have hle : ∏ p ∈ P, (p : ℝ) ^ e p ≤ |(z : ℝ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.2 hz) ((dvd_abs _ _).2 h)
  have hpos : 0 < ∏ p ∈ P, (p : ℝ) ^ e p :=
    (Finset.prod_nonneg fun _ _ => by positivity).lt_of_ne' (by exact_mod_cast hd)
  calc ∑ p ∈ P, (e p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ e p) := by
        rw [Real.log_prod fun p hp => (Finset.prod_ne_zero_iff.1 hpos.ne' p hp)]
        simp [Real.log_pow]
    _ ≤ Real.log |(z : ℝ)| := Real.log_le_log hpos hle
