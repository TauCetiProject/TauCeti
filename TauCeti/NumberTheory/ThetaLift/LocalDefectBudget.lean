/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd

/-!
# The prime-weighted budget of the local defects of theta lifts

The crystalline loss at `p` for a half-gap `h` and a large weight `b` is the multiplicity of `p`
in `(2b)! · (∏ i)^(h³)`, the product over the positive integers `i` with
`b - 30h³ < i ≤ b + 30h³`. The local defect bound at `p` is
`4·10⁶·f·(m/k)·(b·v_p(M) + crystallineLoss h b p)`, where `f` is the number of infinite places of
the CM field, `m` the chain length, `k` the source rank and `M` the auxiliary level.

Charged against a common clearing budget with weight `log p`, all crystalline losses together
cost at most the logarithm of the one integer `(2b)! · (∏ i)^(h³)`
(`sum_crystallineLoss_mul_log_le`). Under the scale inequalities `2 ≤ b`, `h⁶ ≤ b` and
`M ≤ b²²` of the data, the local defect bounds then fit the main term
`4·10⁶·e¹⁸⁰·f·(m/k)·b·log b` (`sum_localDefectBound_mul_log_le`), the defect hypothesis `hdefect`
of `TauCeti.ThetaLift.sum_clearing_cost_mul_log_le` in `Clearing/Budget.lean`.

## Main results

* `TauCeti.ThetaLift.crystallineLoss`, `TauCeti.ThetaLift.localDefectBound`: the crystalline
  loss and the local defect bound at `p`.
* `TauCeti.ThetaLift.sum_crystallineLoss_mul_log_le`: the `log p`-weighted sum of the
  crystalline losses over any finite set is at most `2b log (2b) + 60h⁶ log (b + 30h³)`.
* `TauCeti.ThetaLift.sum_localDefectBound_mul_log_le`: the `log p`-weighted sum of the local
  defect bounds over any finite set is at most `4·10⁶·e¹⁸⁰·f·(m/k)·b·log b`.

## Provenance

* The definitions are `New.Selmer.crystallineLoss` (`New/Congruences/LocalLoss/Basic.lean`) and
  `New.Selmer.localDefectBound` (`New/Congruences/FirstOrder/TraceRelations.lean`), and the
  estimates follow `New.Selmer.prod_Ioc_natB_le_pow`, `New.Selmer.sum_defectBound_mul_log_le` and
  `New.Selmer.sum_localDefectBound_mul_log_le` (`New/Congruences/FitTwistsExist.lean`), all in
  lsernau/grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
  Copyright 2026 Anthropic, PBC).
* Ports the closed Tau Ceti PR #48533 by sqrt-of-2.
-/

public section

open Finset Real

namespace TauCeti.ThetaLift

/-- The crystalline loss at `p` for half-gap `h` and large weight `b`: the multiplicity of `p`
in `(2b)!` times the `h³`-th power of the product of the positive integers `i` with
`b - 30h³ < i ≤ b + 30h³`. Natural subtraction keeps only positive factors when `b < 30h³`. -/
def crystallineLoss (h b p : ℕ) : ℕ :=
  ((2 * b).factorial * (∏ i ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), i) ^ (h ^ 3)).factorization p

/-- The crystalline loss is the multiplicity in the factorial and short-product integer. -/
theorem crystallineLoss_def (h b p : ℕ) :
    crystallineLoss h b p =
      ((2 * b).factorial *
        (∏ i ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), i) ^ (h ^ 3)).factorization p :=
  (rfl)

/-- At half-gap zero only the factorial contributes to the crystalline loss. -/
@[simp]
theorem crystallineLoss_zero_left (b p : ℕ) :
    crystallineLoss 0 b p = (2 * b).factorial.factorization p := by
  simp [crystallineLoss_def]

/-- The crystalline loss vanishes at a non-prime `p`. -/
@[simp]
theorem crystallineLoss_of_not_prime (h b : ℕ) {p : ℕ} (hp : ¬p.Prime) :
    crystallineLoss h b p = 0 := by
  rw [crystallineLoss_def, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The local defect bound at `p`: the level loss `b·v_p(M)` plus the crystalline loss, scaled
by `4·10⁶·f·(m/k)`. Here `f` is the number of infinite places of the CM field, `m` the chain
length, `k` the source rank, `M` the auxiliary level, `h` the half-gap and `b` the large
weight. -/
noncomputable def localDefectBound (f m k M h b p : ℕ) : ℝ :=
  4 * 10 ^ 6 * f * ((m : ℝ) / k) * (b * (M.factorization p : ℝ) + crystallineLoss h b p)

/-- The local defect bound is the scaled sum of the level and crystalline losses. -/
theorem localDefectBound_def (f m k M h b p : ℕ) :
    localDefectBound f m k M h b p =
      4 * 10 ^ 6 * f * ((m : ℝ) / k) * (b * (M.factorization p : ℝ) + crystallineLoss h b p) :=
  (rfl)

/-- The local defect bound is nonnegative, also when the source rank `k` is zero. -/
theorem localDefectBound_nonneg (f m k M h b p : ℕ) : 0 ≤ localDefectBound f m k M h b p := by
  rw [localDefectBound_def]
  positivity

/-- The local defect bound vanishes at a non-prime `p`. -/
@[simp]
theorem localDefectBound_of_not_prime (f m k M h b : ℕ) {p : ℕ} (hp : ¬p.Prime) :
    localDefectBound f m k M h b p = 0 := by
  rw [localDefectBound_def, crystallineLoss_of_not_prime h b hp,
    Nat.factorization_eq_zero_of_not_prime M hp]
  simp

/-- On any finite set of natural numbers the `log p`-weighted crystalline losses are at most
`2b log (2b) + 60h⁶ log (b + 30h³)`: the logarithm of `(2b)!` is at most `2b log (2b)`, and the
short product has at most `60h³` factors, each at most `b + 30h³`. -/
theorem sum_crystallineLoss_mul_log_le (h b : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (crystallineLoss h b p : ℝ) * log p ≤
      2 * b * log (2 * b) + 60 * (h : ℝ) ^ 6 * log (b + 30 * h ^ 3) := by
  set I := Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3) with hI
  have hmem {i : ℕ} (hi : i ∈ I) : b - 30 * h ^ 3 < i ∧ i ≤ b + 30 * h ^ 3 := by
    rwa [hI, mem_Ioc] at hi
  have hpos {i : ℕ} (hi : i ∈ I) : (0 : ℝ) < i := by exact_mod_cast (hmem hi).1.pos
  have hfac : log ((2 * b).factorial : ℝ) ≤ 2 * b * log (2 * b) := by
    rcases b.eq_zero_or_pos with rfl | _
    · simp
    have hle : ((2 * b).factorial : ℝ) ≤ ((2 * b : ℕ) : ℝ) ^ (2 * b) := by
      exact_mod_cast (2 * b).factorial_le_pow
    have := (log_le_log (by positivity) hle).trans_eq (log_pow _ _)
    push_cast at this
    exact this
  have hw0 : 0 ≤ log ((b : ℝ) + 30 * h ^ 3) := by
    have := log_natCast_nonneg (b + 30 * h ^ 3)
    push_cast at this
    exact this
  have hcard : (I.card : ℝ) ≤ 60 * (h : ℝ) ^ 3 := by
    have : I.card ≤ 60 * h ^ 3 := by rw [hI, Nat.card_Ioc]; omega
    exact_mod_cast this
  have hshort : log (∏ i ∈ I, (i : ℝ)) ≤ 60 * (h : ℝ) ^ 3 * log (b + 30 * h ^ 3) := by
    rw [log_prod fun i hi ↦ (hpos hi).ne']
    calc
      _ ≤ ∑ _i ∈ I, log ((b : ℝ) + 30 * h ^ 3) :=
        sum_le_sum fun i hi ↦ log_le_log (hpos hi) (by exact_mod_cast (hmem hi).2)
      _ = I.card * log ((b : ℝ) + 30 * h ^ 3) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hw0
  have hprod : (∏ i ∈ I, (i : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun i hi ↦ (hpos hi).ne'
  simp only [crystallineLoss_def]
  refine (Nat.sum_factorization_mul_log_le_log _ S).trans ?_
  push_cast
  rw [← hI, log_mul (by positivity) (pow_ne_zero _ hprod), log_pow]
  push_cast
  calc
    _ ≤ 2 * b * log (2 * b) + (h : ℝ) ^ 3 * (60 * (h : ℝ) ^ 3 * log (b + 30 * h ^ 3)) :=
      add_le_add hfac (mul_le_mul_of_nonneg_left hshort (by positivity))
    _ = _ := by ring

/-- The scalar part of the local defect budget: with `2 ≤ b`, `h⁶ ≤ b` and `M ≤ b²²`, the level
loss `b log M` and the crystalline bound of `sum_crystallineLoss_mul_log_le` add up to at most
`386 b log b`. -/
private theorem budget_le {M h b : ℕ} (hb : 2 ≤ b) (hgap : h ^ 6 ≤ b) (hM : M ≤ b ^ 22) :
    b * log (M : ℝ) + (2 * b * log (2 * b) + 60 * (h : ℝ) ^ 6 * log (b + 30 * h ^ 3)) ≤
      386 * (b * log b) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hg : (h : ℝ) ^ 6 ≤ b := by exact_mod_cast hgap
  have hlogb : 0 ≤ log (b : ℝ) := log_nonneg (by linarith)
  -- A positive real at most `b ^ n` has logarithm at most `n * log b`.
  have key {x : ℝ} {n : ℕ} (hx : 0 < x) (hxb : x ≤ (b : ℝ) ^ n) : log x ≤ n * log b :=
    (log_le_log hx hxb).trans_eq (log_pow _ _)
  have hlogM : log (M : ℝ) ≤ 22 * log b := by
    rcases M.eq_zero_or_pos with rfl | hM₀
    · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 22) hlogb
    · exact_mod_cast key (by exact_mod_cast hM₀) (by exact_mod_cast hM)
  have hlog2b : log (2 * (b : ℝ)) ≤ 2 * log b := by
    have h2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    exact_mod_cast key (n := 2) (by positivity) h2
  have h3 : (h : ℝ) ^ 3 ≤ b := by nlinarith [sq_nonneg ((h : ℝ) ^ 3 - 1)]
  have hlogw : log ((b : ℝ) + 30 * h ^ 3) ≤ 6 * log b := by
    have h32 : (32 : ℝ) ≤ (b : ℝ) ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb' 5
      norm_num at this
      exact this
    have hw : (b : ℝ) + 30 * h ^ 3 ≤ (b : ℝ) ^ 6 := by
      rw [pow_succ]
      nlinarith
    exact_mod_cast key (by positivity) hw
  have hw0 : 0 ≤ log ((b : ℝ) + 30 * h ^ 3) := by
    have := log_natCast_nonneg (b + 30 * h ^ 3)
    push_cast at this
    exact this
  have t1 := mul_le_mul_of_nonneg_left hlogM (b.cast_nonneg (α := ℝ))
  have t2 := mul_le_mul_of_nonneg_left hlog2b (by positivity : (0 : ℝ) ≤ 2 * b)
  have t3 : 60 * (h : ℝ) ^ 6 * log ((b : ℝ) + 30 * h ^ 3) ≤ 60 * b * (6 * log b) :=
    mul_le_mul (by linarith) hlogw hw0 (by positivity)
  linarith

/-- With `2 ≤ b`, `h⁶ ≤ b` and auxiliary level `M ≤ b²²`, the `log p`-weighted local defect
bounds over any finite set of natural numbers are at most `4·10⁶·e¹⁸⁰·f·(m/k)·b·log b`. This is
the defect hypothesis `hdefect` of `TauCeti.ThetaLift.sum_clearing_cost_mul_log_le`. -/
theorem sum_localDefectBound_mul_log_le (S : Finset ℕ) {f m k M h b : ℕ}
    (hb : 2 ≤ b) (hgap : h ^ 6 ≤ b) (hM : M ≤ b ^ 22) :
    ∑ p ∈ S, localDefectBound f m k M h b p * log p ≤
      4 * 10 ^ 6 * exp 180 * f * ((m : ℝ) / k) * b * log b := by
  have he : (386 : ℝ) ≤ exp 180 := by
    linarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 180)]
  have hA : 0 ≤ 4 * 10 ^ 6 * (f : ℝ) * ((m : ℝ) / k) := by positivity
  calc
    _ = 4 * 10 ^ 6 * (f : ℝ) * ((m : ℝ) / k) *
          (b * ∑ p ∈ S, (M.factorization p : ℝ) * log p +
            ∑ p ∈ S, (crystallineLoss h b p : ℝ) * log p) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun p _ ↦ by rw [localDefectBound_def]; ring
    _ ≤ 4 * 10 ^ 6 * (f : ℝ) * ((m : ℝ) / k) * (386 * (b * log b)) := by
      refine mul_le_mul_of_nonneg_left (le_trans (add_le_add ?_
        (sum_crystallineLoss_mul_log_le h b S)) (budget_le hb hgap hM)) hA
      exact mul_le_mul_of_nonneg_left (M.sum_factorization_mul_log_le_log S) (by positivity)
    _ ≤ 4 * 10 ^ 6 * (f : ℝ) * ((m : ℝ) / k) * (exp 180 * (b * log b)) := by
      gcongr
    _ = _ := by ring

end TauCeti.ThetaLift
