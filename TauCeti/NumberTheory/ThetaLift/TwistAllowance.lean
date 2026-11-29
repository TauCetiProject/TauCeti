/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The prime-weighted budget of the theta-lift twist allowance

The local allowance for ramification of a twist consists of a multiple of the prime
multiplicity of the finite reduction group order, together with a positive geometric term.
When these allowances are charged against a common clearing budget, their `log p`-weighted
sum is controlled by the logarithm of the group order, even though the geometric term is
nonzero at every prime.

The allowance follows `New.Selmer.twistError` in
`New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`, and the exponent `999` follows
`New.Selmer.isNegligible_twistError` in `New/Congruences/FitTwistsExist.lean`, both in
lsernau/grh-lean (commit `72fead1`).
-/

public section

namespace TauCeti.ThetaLift

open Real

/-- The allowance at `p` for a twist of a lift of rank `r`, with `f` infinite places and
finite reduction group order `n`. The prime multiplicity is read from `n.factorization`. -/
noncomputable def twistAllowance (f r n p : ℕ) : ℝ :=
  (4 * (f : ℝ) + 3) * r * n.factorization p + (1 / 2 : ℝ) ^ p

/-- The local twist allowance is the scaled prime multiplicity plus `2⁻ᵖ`. -/
theorem twistAllowance_def (f r n p : ℕ) :
    twistAllowance f r n p = (4 * (f : ℝ) + 3) * r * n.factorization p + (1 / 2 : ℝ) ^ p :=
  (rfl)

/-- The geometric term makes the twist allowance strictly positive, even at primes not
dividing the reduction group order. -/
theorem twistAllowance_pos (f r n p : ℕ) : 0 < twistAllowance f r n p := by
  rw [twistAllowance_def]
  positivity

/-- On any finite set of primes the logarithmic charge of the twist allowance is at most
`(4f + 3) r log n + 2`. The same bound holds on a finite set of natural numbers because
`n.factorization` gives zero multiplicity at nonprimes. -/
theorem sum_twistAllowance_mul_log_le (f r n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, twistAllowance f r n p * log p ≤ (4 * (f : ℝ) + 3) * r * log n + 2 := by
  have hfactor : ∑ p ∈ S, (n.factorization p : ℝ) * log p ≤ log n := by
    rw [log_nat_eq_sum_factorization n, Finsupp.sum]
    calc
      _ ≤ ∑ p ∈ S ∪ n.factorization.support, (n.factorization p : ℝ) * log p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
      _ = _ := (Finset.sum_subset Finset.subset_union_right fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]).symm
  have hgeom : ∑ p ∈ S, (1 / 2 : ℝ) ^ p * log p ≤ 2 := by
    have hhalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hsum : HasSum (fun p : ℕ ↦ (p : ℝ) * (1 / 2 : ℝ) ^ p) 2 := by
      convert hasSum_coe_mul_geometric_of_norm_lt_one hhalf using 1
      norm_num
    refine (Finset.sum_le_sum fun p _ ↦ ?_).trans
      (sum_le_hasSum S (fun p _ ↦ by positivity) hsum)
    rw [mul_comm ((p : ℝ))]
    exact mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg p)) (by positivity)
  calc
    _ = ((4 * (f : ℝ) + 3) * r) * (∑ p ∈ S, (n.factorization p : ℝ) * log p) +
        ∑ p ∈ S, (1 / 2 : ℝ) ^ p * log p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [twistAllowance_def]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hfactor (by positivity)) hgeom

/-- The twist allowance is negligible with exponent `999` in the cutoff `x` when the number
of infinite places, the rank and the logarithm of the reduction group order are in the
indicated polynomial ranges. -/
theorem sum_twistAllowance_mul_log_le_pow {x f r n : ℕ} (hx : 2 ≤ x)
    (hf : f ≤ x ^ 12) (hr : r ≤ 3 * x ^ 5) (hn : log n ≤ (x : ℝ) ^ 32) (S : Finset ℕ) :
    ∑ p ∈ S, twistAllowance f r n p * log p ≤ (x : ℝ) ^ 999 := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₁ : (1 : ℝ) ≤ x := by linarith
  have hf' : (f : ℝ) ≤ (x : ℝ) ^ 12 := by exact_mod_cast hf
  have hr' : (r : ℝ) ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast hr
  have hCoeff : 4 * (f : ℝ) + 3 ≤ 7 * (x : ℝ) ^ 12 := by
    linarith only [hf', one_le_pow₀ hx₁ (n := 12)]
  calc
    _ ≤ (4 * (f : ℝ) + 3) * r * log n + 2 := sum_twistAllowance_mul_log_le f r n S
    _ ≤ (7 * (x : ℝ) ^ 12) * (3 * (x : ℝ) ^ 5) * (x : ℝ) ^ 32 + 2 := by gcongr
    _ = 21 * (x : ℝ) ^ 49 + 2 := by ring
    _ ≤ 23 * (x : ℝ) ^ 49 := by linarith only [one_le_pow₀ hx₁ (n := 49)]
    _ ≤ (x : ℝ) ^ 5 * (x : ℝ) ^ 49 := by
      gcongr
      exact (by norm_num : (23 : ℝ) ≤ 2 ^ 5).trans (by gcongr)
    _ ≤ (x : ℝ) ^ 999 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hx₁ (by decide)

end TauCeti.ThetaLift
