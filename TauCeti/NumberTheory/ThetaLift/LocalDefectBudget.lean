/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.PrimeFactors.LogMultiplicity

/-!
# The logarithmic budget for local defects of theta lifts

The crystalline loss at a prime is the multiplicity of that prime in a factorial times a
power of a short product centered at the large weight `b`. Summing the local losses with
logarithmic weights reduces the budget to the size of this one integer. The resulting bound
controls the contribution of local defects to the denominators used to clear projections
onto theta lifts.

The loss and the budget are those of `New.Selmer.crystallineLoss`, `New.Selmer.localDefectBound`
and `New.Selmer.sum_localDefectBound_mul_log_le` in `New/Congruences/LocalLoss/Basic.lean`,
`New/Congruences/FirstOrder/TraceRelations.lean` and `New/Congruences/FitTwistsExist.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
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

/-- The local defect allowance after summing over the places of a cyclotomic host. Here `f`
counts infinite places, `m` is the chain length, `k` the source rank, and `M` the auxiliary
level. -/
noncomputable def localDefectBound (f m k M h b : ℕ) (p : Nat.Primes) : ℝ :=
  4 * 10 ^ 6 * f * ((m : ℝ) / k) *
    (b * (multiplicity p.val M : ℝ) + crystallineLoss h b p)

/-- The local allowance is the sum of the level and crystalline losses with the common rank
and place-count factor. -/
theorem localDefectBound_def (f m k M h b : ℕ) (p : Nat.Primes) :
    localDefectBound f m k M h b p =
      4 * 10 ^ 6 * f * ((m : ℝ) / k) *
        (b * (multiplicity p.val M : ℝ) + crystallineLoss h b p) := (rfl)

/-- The crystalline loss summed over any finite set of primes is bounded by the size of the
factorial and the number and maximum size of the factors in the short interval. -/
theorem sum_crystallineLoss_mul_log_le (h b : ℕ) (s : Finset Nat.Primes) :
    ∑ p ∈ s, (crystallineLoss h b p : ℝ) * log p.val ≤
      (2 * b : ℝ) * log (2 * b) + 60 * (h : ℝ) ^ 6 * log (b + 30 * h ^ 3) := by
  let I := Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3)
  have hI : Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3) = I := rfl
  have hpos (i : ℕ) (hi : i ∈ I) : 0 < i := (Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1
  have hfac : log ((2 * b : ℕ).factorial : ℝ) ≤ (2 * b : ℝ) * log (2 * b) := by
    calc
      _ ≤ log (((2 * b : ℕ) ^ (2 * b) : ℕ) : ℝ) :=
        log_le_log (by positivity) (by exact_mod_cast (2 * b).factorial_le_pow)
      _ = _ := by push_cast; rw [log_pow]; push_cast; rfl
  have hcard : I.card ≤ 60 * h ^ 3 := by
    dsimp only [I]
    rw [Nat.card_Ioc]
    omega
  have hshort : log (∏ i ∈ I, (i : ℝ)) ≤ 60 * (h : ℝ) ^ 3 * log (b + 30 * h ^ 3) := by
    rw [log_prod fun i hi ↦ by exact_mod_cast (hpos i hi).ne']
    calc
      _ ≤ ∑ _i ∈ I, log ((b + 30 * h ^ 3 : ℕ) : ℝ) := sum_le_sum fun i hi ↦
        log_le_log (by exact_mod_cast hpos i hi) (by exact_mod_cast (mem_Ioc.mp hi).2)
      _ ≤ _ := by
        have hcard' : (I.card : ℝ) ≤ 60 * (h : ℝ) ^ 3 := by exact_mod_cast hcard
        have hh := mul_le_mul_of_nonneg_right hcard' (log_natCast_nonneg (b + 30 * h ^ 3))
        push_cast at hh
        simpa only [sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat] using hh
  simp only [crystallineLoss_def]
  refine (Nat.sum_multiplicity_mul_log_le_log _ _).trans ?_
  rw [hI]
  push_cast
  rw [log_mul (by positivity) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
    fun i hi ↦ by exact_mod_cast (hpos i hi).ne')), log_pow]
  push_cast
  calc
    _ ≤ (2 * b : ℝ) * log (2 * b) +
        (h : ℝ) ^ 3 * (60 * (h : ℝ) ^ 3 * log (b + 30 * h ^ 3)) :=
      add_le_add hfac (mul_le_mul_of_nonneg_left hshort (by positivity))
    _ = _ := by ring

/-- With `h⁶ ≤ b` and the auxiliary level at most `b²²`, the local defect allowances fit
within the logarithmic clearing budget, uniformly in the finite set of primes. -/
theorem sum_localDefectBound_mul_log_le (s : Finset Nat.Primes) {f m k M h b : ℕ}
    (hb : 2 ≤ b) (hgap : h ^ 6 ≤ b) (hM : M ≤ b ^ 22) :
    ∑ p ∈ s, localDefectBound f m k M h b p * log p.val ≤
      4 * 10 ^ 6 * exp 180 * f * ((m : ℝ) / k) * b * log b := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hg : (h : ℝ) ^ 6 ≤ b := by exact_mod_cast hgap
  have hbLog : 0 ≤ log (b : ℝ) := log_natCast_nonneg b
  have hMLog : log (M : ℝ) ≤ 22 * log (b : ℝ) := by
    by_cases hM₀ : M = 0
    · simp [hM₀, hbLog]
    have hh := log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hM₀ : 0 < (M : ℝ))
      (by exact_mod_cast hM : (M : ℝ) ≤ (b : ℝ) ^ 22)
    simpa only [log_pow, Nat.cast_ofNat] using hh
  have h₂ : log (2 * (b : ℝ)) ≤ 2 * log (b : ℝ) := by
    have hh := log_le_log (by positivity : 0 < 2 * (b : ℝ))
      (by nlinarith : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2)
    simpa only [log_pow, Nat.cast_ofNat] using hh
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
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) hupper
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
          · exact (Nat.sum_multiplicity_mul_log_le_log M s).trans hMLog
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
