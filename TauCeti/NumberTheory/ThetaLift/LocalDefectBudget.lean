/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# The logarithmic budget for local defects of theta lifts

The crystalline loss at a prime is the multiplicity of that prime in a factorial times a
power of a short product centered at the large weight `b`. Summing the local losses with
logarithmic weights reduces the budget to the size of this one integer. The resulting bound
controls the contribution of local defects to the denominators used to clear projections
onto theta lifts.

Adapted from lsernau/grh-lean:
* `New.Selmer.crystallineLoss` in
  [LocalLoss/Basic.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/LocalLoss/Basic.lean#L118).
* `New.Selmer.localDefectBound` in
  [FirstOrder/TraceRelations.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/TraceRelations.lean#L99).
* `New.Selmer.prod_Ioc_natB_le_pow`, `New.Selmer.sum_defectBound_mul_log_le`, and
  `New.Selmer.sum_localDefectBound_mul_log_le` in
  [FitTwistsExist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L85-L152).
-/

public section

open Finset Real

namespace TauCeti.ThetaLift

/-- Crystalline loss at `p` for half-gap `h` and large weight `b`. The interval product
includes only positive integers, even if `b < 30h³`. -/
noncomputable def crystallineLoss (h b : ℕ) (p : Nat.Primes) : ℕ :=
  multiplicity p.val
    ((2 * b).factorial * (∏ i ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), i) ^ (h ^ 3))

/-- The crystalline loss is the prime multiplicity in the factorial and short-product integer. -/
theorem crystallineLoss_def (h b : ℕ) (p : Nat.Primes) :
    crystallineLoss h b p = multiplicity p.val
      ((2 * b).factorial * (∏ i ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), i) ^ (h ^ 3)) := (rfl)

/-- The product at half-gap zero contributes no loss. -/
@[simp] theorem crystallineLoss_zero_gap (b : ℕ) (p : Nat.Primes) :
    crystallineLoss 0 b p = multiplicity p.val (2 * b).factorial := by
  simp [crystallineLoss_def]

/-- The local defect allowance is `4 * f` times the local loss, where `f` counts the infinite
places of the CM field `E`. Here `m` is the chain length, `k` the source rank, and `M` the
auxiliary level. -/
noncomputable def localDefectBound (f m k M h b : ℕ) (p : Nat.Primes) : ℝ :=
  4 * 10 ^ 6 * f * ((m : ℝ) / k) *
    (b * (multiplicity p.val M : ℝ) + crystallineLoss h b p)

/-- The local allowance is the sum of the level and crystalline losses with the common rank
and place-count factor. -/
theorem localDefectBound_def (f m k M h b : ℕ) (p : Nat.Primes) :
    localDefectBound f m k M h b p =
      4 * 10 ^ 6 * f * ((m : ℝ) / k) *
        (b * (multiplicity p.val M : ℝ) + crystallineLoss h b p) := (rfl)

/-- The local defect allowance is nonnegative, including when the source rank is zero. -/
theorem localDefectBound_nonneg (f m k M h b : ℕ) (p : Nat.Primes) :
    0 ≤ localDefectBound f m k M h b p := by
  rw [localDefectBound_def]
  positivity

private theorem log_natCast_le_mul_log_of_le_pow {x y n : ℕ} (h : x ≤ y ^ n) :
    log (x : ℝ) ≤ (n : ℝ) * log (y : ℝ) := by
  rw [← log_pow, ← Nat.cast_pow, ← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
  exact posLog_le_posLog (neg_one_lt_zero.le.trans (Nat.cast_nonneg _)) (by exact_mod_cast h)

/-- The crystalline loss summed over any finite set of primes is bounded by the size of the
factorial and the number and maximum size of the factors in the short interval. -/
theorem sum_crystallineLoss_mul_log_le (h b : ℕ) (s : Finset Nat.Primes) :
    ∑ p ∈ s, (crystallineLoss h b p : ℝ) * log p.val ≤
      (2 * b : ℝ) * log (2 * b) + 60 * (h : ℝ) ^ 6 * log (b + 30 * h ^ 3) := by
  let I := Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3)
  have hI : Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3) = I := rfl
  have hmem {i : ℕ} (hi : i ∈ I) : b - 30 * h ^ 3 < i ∧ i ≤ b + 30 * h ^ 3 :=
    mem_Ioc.mp (hI ▸ hi)
  have hpos {i : ℕ} (hi : i ∈ I) : 0 < i := (Nat.zero_le _).trans_lt (hmem hi).1
  have hfac : log ((2 * b : ℕ).factorial : ℝ) ≤ (2 * b : ℝ) * log (2 * b) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      log_natCast_le_mul_log_of_le_pow (2 * b).factorial_le_pow
  have hcard : I.card ≤ 60 * h ^ 3 := by
    dsimp only [I]
    rw [Nat.card_Ioc]
    omega
  have hshort : log (∏ i ∈ I, (i : ℝ)) ≤ 60 * (h : ℝ) ^ 3 * log (b + 30 * h ^ 3) := by
    rw [log_prod fun i hi ↦ by exact_mod_cast (hpos hi).ne']
    have hsum := sum_le_card_nsmul I (fun i : ℕ ↦ log (i : ℝ))
      (log ((b + 30 * h ^ 3 : ℕ) : ℝ)) fun i hi ↦
        log_le_log (by exact_mod_cast hpos hi) (by exact_mod_cast (hmem hi).2)
    rw [nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
      (log_natCast_nonneg (b + 30 * h ^ 3))
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hh
  simp only [crystallineLoss_def]
  refine (Nat.sum_multiplicity_mul_log_le_log _ s le_rfl).trans ?_
  rw [hI]
  push_cast
  rw [log_mul (by positivity) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
    fun i hi ↦ by exact_mod_cast (hpos hi).ne')), log_pow]
  push_cast
  calc
    _ ≤ (2 * b : ℝ) * log (2 * b) +
        (h : ℝ) ^ 3 * (60 * (h : ℝ) ^ 3 * log (b + 30 * h ^ 3)) :=
      add_le_add hfac (mul_le_mul_of_nonneg_left hshort (by positivity))
    _ = _ := by ring

/-- With `2 ≤ b`, `h⁶ ≤ b`, and the auxiliary level at most `b²²`, the local defect allowances
fit within the logarithmic clearing budget, uniformly in the finite set of primes. -/
theorem sum_localDefectBound_mul_log_le (s : Finset Nat.Primes) {f m k M h b : ℕ}
    (hb : 2 ≤ b) (hgap : h ^ 6 ≤ b) (hM : M ≤ b ^ 22) :
    ∑ p ∈ s, localDefectBound f m k M h b p * log p.val ≤
      4 * 10 ^ 6 * exp 180 * f * ((m : ℝ) / k) * b * log b := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hg : (h : ℝ) ^ 6 ≤ b := by exact_mod_cast hgap
  have h₂ : log (2 * (b : ℝ)) ≤ 2 * log (b : ℝ) := by
    have hpow : 2 * b ≤ b ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right b hb
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using log_natCast_le_mul_log_of_le_pow hpow
  have h₃ : (h : ℝ) ^ 3 ≤ b := by nlinarith [sq_nonneg ((h : ℝ) ^ 3 - 1)]
  have h₆ : log ((b : ℝ) + 30 * h ^ 3) ≤ 6 * log (b : ℝ) := by
    have hpow : (32 : ℝ) ≤ (b : ℝ) ^ 5 := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb' 5
      norm_num at hpow
      exact hpow
    have hupper : (b : ℝ) + 30 * h ^ 3 ≤ (b : ℝ) ^ 6 := by
      rw [pow_succ]
      exact (by linarith : (b : ℝ) + 30 * h ^ 3 ≤ 32 * b).trans
        (mul_le_mul_of_nonneg_right hpow (by positivity))
    have hupper' : b + 30 * h ^ 3 ≤ b ^ 6 := by exact_mod_cast hupper
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      log_natCast_le_mul_log_of_le_pow hupper'
  have he : (386 : ℝ) ≤ exp 180 := by
    linarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 180)]
  let A : ℝ := 4 * 10 ^ 6 * f * ((m : ℝ) / k)
  calc
    _ = A * ((b : ℝ) * (∑ p ∈ s, (multiplicity p.val M : ℝ) * log p.val) +
        ∑ p ∈ s, (crystallineLoss h b p : ℝ) * log p.val) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun p _ ↦ by rw [localDefectBound_def]; dsimp only [A]; ring
    _ ≤ A * ((b : ℝ) * (22 * log b) + 2 * b * (2 * log b) + 60 * b * (6 * log b)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ (b : ℝ) * (22 * log b) + (2 * b * log (2 * b) +
            60 * (h : ℝ) ^ 6 * log (b + 30 * h ^ 3)) := by
          gcongr
          · simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat] using
              Nat.sum_multiplicity_mul_log_le_log M s hM
          · exact sum_crystallineLoss_mul_log_le h b s
        _ ≤ _ := by
          rw [← add_assoc]
          gcongr
          have hh : 0 ≤ 30 * (h : ℝ) ^ 3 := by positivity
          exact log_nonneg (by linarith)
    _ = 386 * (A * b * log b) := by ring
    _ ≤ exp 180 * (A * b * log b) := by gcongr
    _ = _ := by dsimp only [A]; ring

end TauCeti.ThetaLift
