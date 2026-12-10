/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd

/-!
# The prime-weighted budget of the theta-lift twist allowance

The local allowance for ramification of a twist is a multiple `(4f + 3) r` of the prime
multiplicity of the finite reduction group order `n`, plus the geometric term `2⁻ᵖ`. Charged
against a common clearing budget with weight `log p`, the multiplicity term is at most
`(4f + 3) r log n`, and the geometric term, although nonzero at every prime, adds at most `2`
(`sum_twistAllowance_mul_log_le`). With the polynomial sizes of the data this is at most `x ^ 999`
(`sum_twistAllowance_mul_log_le_pow`).

## Main results

* `TauCeti.ThetaLift.twistAllowance_pos`: the allowance is positive at every `p`.
* `TauCeti.ThetaLift.twistAllowance_of_factorization_eq_zero`, `twistAllowance_rank_zero`: only
  the geometric term remains off the prime factors of `n` and at rank zero.
* `TauCeti.ThetaLift.sum_twistAllowance_mul_log_le`: the `log p`-weighted sum over any finite
  set is at most `(4f + 3) r log n + 2`.
* `TauCeti.ThetaLift.sum_twistAllowance_mul_log_le_pow`: under the size bounds it is at most
  `x ^ 999`.

## Provenance

* The allowance is `New.Selmer.twistError` in
  `New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`. The decomposition of the sum and
  the exponent `999` follow `New.Selmer.isNegligible_twistError` in
  `New/Congruences/FitTwistsExist.lean`, and the two estimates follow
  `New.Selmer.sum_padicValNat_mul_log_le` and `New.Selmer.sum_half_pow_mul_log_le`, all in
  lsernau/grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #48637](https://github.com/TauCetiProject/TauCeti/pull/48637).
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

/-- Off the prime factors of the reduction group order only the geometric term remains. -/
@[simp]
theorem twistAllowance_of_factorization_eq_zero {f r n p : ℕ} (h : n.factorization p = 0) :
    twistAllowance f r n p = (1 / 2 : ℝ) ^ p := by
  simp [twistAllowance_def, h]

/-- At rank zero only the geometric term remains. -/
@[simp]
theorem twistAllowance_rank_zero (f n p : ℕ) :
    twistAllowance f 0 n p = (1 / 2 : ℝ) ^ p := by
  simp [twistAllowance_def]

/-- On any finite set of natural numbers the logarithmic charge of the twist allowance is at most
`(4f + 3) r log n + 2`. The multiplicity term is at most `(4f + 3) r log n`, since the
multiplicity vanishes at nonprimes, and the geometric term is at most `2`, since
`∑ₚ 2⁻ᵖ log p ≤ ∑ₚ p 2⁻ᵖ = 2` over all natural numbers. -/
theorem sum_twistAllowance_mul_log_le (f r n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, twistAllowance f r n p * log p ≤ (4 * (f : ℝ) + 3) * r * log n + 2 := by
  have hfactor : ∑ p ∈ S, (n.factorization p : ℝ) * log p ≤ log n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    rw [← Finset.sum_filter_of_ne (p := Nat.Prime) fun p _ h ↦ by_contra fun hp ↦ h (by
      simp [Nat.factorization_eq_zero_of_not_prime n hp])]
    exact Nat.sum_mul_log_le_log_of_prime _ hn (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      fun p _ ↦ Nat.ordProj_dvd n p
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
