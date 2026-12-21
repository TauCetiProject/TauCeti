/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Probability.EvolutionaryAlgorithm.ElitistKernel
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import TauCeti.Logic.Equiv.BitFlip
import TauCeti.NumberTheory.Harmonic.Basic
import TauCeti.Probability.Distributions.Bernoulli.UniqueSuccess
import TauCeti.Probability.MarkovChain.MeanHittingTime.Drift

/-!
# Time to optimize OneMax by elitist selection and standard bit mutation

The elitist OneMax chain uses standard bit mutation and accepts a new string whenever it
has at least as many ones as the current string. From a string of length `n` with `k` zeros,
flipping just one of those zeros increases the score by one. At any mutation rate, summing the
reciprocals of the improvement probability bounds over the remaining fitness levels gives
an upper bound on the mean time to reach the all-ones string.

## Main results

* `TauCeti.oneMax_symmDiff_eq_add_one`: flipping just one zero increases OneMax by one.
* `TauCeti.le_elitistKernel_oneMax_bitFlipMask_apply_setOf_gt`: at mutation rate `p`, the
  probability of improvement is at least `k p (1 - p)^(n - 1)`.
* `TauCeti.meanHittingTime_oneMax_le_harmonic_div` bounds the mean time from each fixed
  start by `H_k / (p (1 - p)^(n - 1))` in `ℝ≥0∞`, where `H_k` is the `k`th harmonic number.
  The bound is zero for an optimal start, including the empty string.
* `TauCeti.meanHittingTime_oneMax_le_harmonic` specializes the bound to
  `n H_k / (1 - 1/n)^(n - 1)` at rate `1/n`.

## References

* S. Droste, T. Jansen and I. Wegener, *On the analysis of the (1+1) evolutionary
  algorithm* (2002), for the classical OneMax runtime analysis.
* B. Doerr, *Probabilistic tools for the analysis of randomized optimization heuristics*,
  arXiv:1801.06733v6 (2021), Theorem 1.8.6 on fitness levels and Lemma 1.10.36(a) for the
  uniform-start bound `e n H_n`. The estimate here retains the initial number of zeros and
  the probability that the other bits stay unchanged.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped symmDiff

namespace TauCeti

variable {n : ℕ}

/-- Flipping just one zero bit increases OneMax by one. -/
theorem oneMax_symmDiff_eq_add_one {x m : Fin n → Bool} {i : Fin n} (hi : x i = false)
    (hm : ∀ j, m j = true ↔ j = i) : oneMax (x ∆ m) = oneMax x + 1 := by
  rw [symmDiff_eq_bitFlip hm]
  have h := card_false_bitFlip_add_one_of_false i hi
  grind [oneMax_add_card_eq_false]

/-- From a string with `k` zeros, the elitist OneMax chain with standard bit mutation at
rate `p` improves with probability at least `k p (1 - p)^(n - 1)`, the probability of flipping
just one zero and no other bit. -/
theorem le_elitistKernel_oneMax_bitFlipMask_apply_setOf_gt (p : unitInterval)
    (x : Fin n → Bool) :
    ENNReal.ofReal (((n - oneMax x : ℕ) : ℝ) * p * (1 - p : ℝ) ^ (n - 1)) ≤
      elitistKernel oneMax (bitFlipMask n p) x {y | oneMax x < oneMax y} := by
  rw [elitistKernel_apply_setOf_gt, ENNReal.ofReal_le_iff_le_toReal (by finiteness),
    ← measureReal_def, bitFlipMask_def]
  have h := le_measureReal_pi_bernoulliMeasure_existsUnique_mem (fun _ : Fin n ↦ p)
    {i | x i = false} p (q := p) (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
  rw [Fintype.card_fin, Nat.eq_sub_of_add_eq' (oneMax_add_card_eq_false x)] at h
  refine h.trans (measureReal_mono ?_)
  rintro m ⟨i, hi, hm⟩
  rw [Set.mem_ofPred_eq, oneMax_symmDiff_eq_add_one (mem_filter.mp hi).2 hm]
  exact Nat.lt_succ_self _

/-- For the elitist OneMax chain with standard bit mutation at rate `p`, the mean time to
reach the all-ones string from a string with `k` zeros is at most `H_k / (p (1 - p)^(n - 1))`.
Division is in `ℝ≥0∞`, so a zero denominator gives `⊤` for `k > 0` and zero for `k = 0`. -/
theorem meanHittingTime_oneMax_le_harmonic_div (p : unitInterval) (x : Fin n → Bool) :
    Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask n p)) (Measure.dirac x)
        {fun _ => true} ≤
      ENNReal.ofReal (harmonic (n - oneMax x) : ℝ) /
        ENNReal.ofReal ((p : ℝ) * (1 - p : ℝ) ^ (n - 1)) := by
  have htarget : {y : Fin n → Bool | n ≤ oneMax y} = {fun _ => true} := by
    ext y
    simp [(oneMax_le y).ge_iff_eq, funext_iff]
  let q (j : ℕ) := ENNReal.ofReal ((j : ℝ) * p * (1 - p : ℝ) ^ (n - 1))
  rw [← htarget]
  refine (Kernel.meanHittingTime_dirac_le_of_fitnessLevels (p := fun i ↦ q (n - i))
    (measurable_of_countable oneMax) (fun y _ ↦ elitistKernel_apply_setOf_lt _ _ y)
    (fun y _ ↦ le_elitistKernel_oneMax_bitFlipMask_apply_setOf_gt p y) x).trans_eq ?_
  -- Reflect the fitness levels to count the remaining zeros from 1 to k.
  rw [sum_Ico_reflect (fun j ↦ (q j)⁻¹) _ (Nat.le_succ n), cast_harmonic_eq_sum_Ioc,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ENNReal.sum_div]
  refine sum_congr ?_ fun j hj ↦ ?_
  · simp [← Ico_add_one_add_one_eq_Ioc, tsub_add_eq_add_tsub (oneMax_le x)]
  dsimp only [q]
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity),
    ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (mem_Ioc.mp hj).1), div_eq_mul_inv]

/-- For the elitist OneMax chain with standard bit mutation at rate `1/n`, the mean time
to reach the all-ones string from a string with `k` zeros is at most
`n H_k / (1 - 1/n)^(n - 1)`. -/
theorem meanHittingTime_oneMax_le_harmonic (p : unitInterval) (hp : (p : ℝ) = 1 / n)
    (x : Fin n → Bool) :
    Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask n p)) (Measure.dirac x)
        {fun _ => true} ≤
      ENNReal.ofReal (n * (harmonic (n - oneMax x) : ℝ) / (1 - 1 / (n : ℝ)) ^ (n - 1)) := by
  refine (meanHittingTime_oneMax_le_harmonic_div p x).trans_eq ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpow : 0 < (1 - 1 / (n : ℝ)) ^ (n - 1) := by
    rcases le_or_gt n 1 with h | h
    · simp [Nat.sub_eq_zero_of_le h]
    · rw [one_div]
      exact pow_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast h))) _
  rw [hp, ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply congrArg ENNReal.ofReal
  field_simp

end TauCeti
