/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.ArithmeticFunction.PrimeFactorTail.Half
public import TauCeti.NumberTheory.ArithmeticFunction.PrimeFactorTail.Interval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Few integers with many large prime factors

For large t the primes up to the moving threshold T contribute at most c − 1/2.
The remaining primes are controlled by an exponential moment.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Lemma 7.3.
* The earlier Lean formalization in `ErdosLean/DuffinSchaeffer/Parts/Anatomy.lean` treats
  the threshold endpoint and absorbs bounded thresholds in the absolute constant.
-/

open Finset Real
public section
namespace TauCeti

private theorem medium_sum {t c : ℝ} (ht : 1 ≤ t) (hl : 100 ≤ log t)
    (hc : 1 ≤ c) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ t ≤ (p : ℝ) ∧ (p : ℝ) ≤ t ^ exp (c - 1)) :
    ∑ p ∈ S, 1 / (p : ℝ) ≤ c - 1 / 2 := by
  let T := t ^ exp (c - 1)
  have ht0 : 0 < t := by linarith
  have htT : t ≤ T := self_le_rpow_of_one_le ht (one_le_exp_iff.mpr (by linarith))
  have hy : 2 ≤ t / 2 := by linarith [log_le_sub_one_of_pos ht0]
  have hlT : 100 ≤ log T := hl.trans (log_le_log ht0 htT)
  have hly : 99 ≤ log (t / 2) := by
    rw [log_div ht0.ne' (by norm_num)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : log (log T) = c - 1 + log (log t) := by
    unfold T
    rw [log_rpow ht0, log_mul (exp_pos _).ne' (by linarith), log_exp]
  have hd : log (log t) - log (log (t / 2)) ≤ 1 / 10 := by
    have hp : 0 < log (t / 2) := by linarith
    rw [← log_div (by linarith) hp.ne']
    refine (log_le_sub_one_of_pos (div_pos (by linarith) hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp, log_div ht0.ne' (by norm_num)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (sum_reciprocal_primes_interval hy (show t / 2 ≤ T by linarith) S
    (fun p hp ↦ ⟨(hs p hp).1, by linarith [(hs p hp).2.1], (hs p hp).2.2⟩)).trans ?_
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₁ : 2 * (log 4 + 4) / log T ≤ 1 / 8 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h₂ : 2 * (log 4 + 4) / log (t / 2) ≤ 1 / 8 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

/-- Above the moving threshold a reciprocal sum of at least one half remains. -/
theorem half_le_largePrimeSum_of_log_le {t c : ℝ} (ht : 1 ≤ t) (hl : 100 ≤ log t)
    (hc : 1 ≤ c) {n : ℕ} (hn : c ≤ largePrimeSum t n) :
    1 / 2 ≤ largePrimeSum (t ^ exp (c - 1)) n := by
  let T := t ^ exp (c - 1)
  have htT : t ≤ T := self_le_rpow_of_one_le ht (one_le_exp_iff.mpr (by linarith))
  let S := n.primeFactors.filter fun p : ℕ ↦ t ≤ (p : ℝ)
  have h := sum_filter_add_sum_filter_not S (fun p : ℕ ↦ T ≤ (p : ℝ))
    (fun p ↦ 1 / (p : ℝ))
  have he : S.filter (fun p : ℕ ↦ T ≤ (p : ℝ)) =
      n.primeFactors.filter (fun p : ℕ ↦ T ≤ (p : ℝ)) := by
    unfold S
    rw [filter_filter]
    exact filter_congr fun p _ ↦ and_iff_right_of_imp (htT.trans ·)
  rw [he] at h
  have hb := medium_sum ht hl hc (S.filter fun p : ℕ ↦ ¬T ≤ (p : ℝ)) (by
    intro p hp
    obtain ⟨hp', hu⟩ := mem_filter.mp hp
    obtain ⟨hpr, hd⟩ := mem_filter.mp hp'
    exact ⟨Nat.prime_of_mem_primeFactors hpr, hd, (lt_of_not_ge hu).le⟩)
  unfold largePrimeSum at hn ⊢
  unfold S T at *
  linarith


/-- Few positive integers below a real cutoff have a large reciprocal sum
of distinct prime divisors at or above t (Koukoulopoulos–Maynard, Lemma 7.3).
The constant is uniform in all three parameters. -/
theorem exists_card_largePrimeSum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x t c : ℝ, 1 ≤ x → 1 ≤ t → 1 ≤ c → c ≤ 10 →
      (↑((Ioc 0 ⌊x⌋₊).filter fun n ↦ c ≤ largePrimeSum t n).card : ℝ) ≤
        C * x * exp (-(t ^ exp (c - 1))) := by
  let C := max (exp (4 * exp 2)) (exp (exp (100 * exp 9)))
  refine ⟨C, (exp_pos _).trans_le (le_max_left _ _), ?_⟩
  intro x t c hx ht hc hu
  let T := t ^ exp (c - 1)
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by linarith
  have htT : t ≤ T := self_le_rpow_of_one_le ht (one_le_exp_iff.mpr (by linarith))
  by_cases hl : 100 ≤ log t
  · have hs : ((Ioc 0 ⌊x⌋₊).filter fun n ↦ c ≤ largePrimeSum t n) ⊆
        ((Ioc 0 ⌊x⌋₊).filter fun n ↦ 1 / 2 ≤ largePrimeSum T n) := by
      intro n hn
      obtain ⟨hn', hc'⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hn', half_le_largePrimeSum_of_log_le ht hl hc hc'⟩
    refine le_trans (Nat.cast_le.mpr (card_le_card hs))
      ((card_largePrimeSum_half_le (ht.trans htT) _).trans ?_)
    rw [mul_comm C x]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.floor_le hx0.le) (le_max_left _ _) (exp_pos _).le hx0.le)
      (exp_pos _).le
  have hT : T ≤ exp (100 * exp 9) := by
    rw [← log_le_log_iff (by unfold T; positivity) (exp_pos _), log_exp]
    unfold T
    rw [log_rpow ht0, mul_comm]
    exact mul_le_mul (le_of_not_ge hl) (exp_le_exp.mpr (by linarith)) (exp_pos _).le
      (by norm_num)
  have hC : exp T ≤ C := (exp_le_exp.mpr hT).trans (le_max_right _ _)
  have hn := card_filter_le (s := Ioc 0 ⌊x⌋₊) (fun n ↦ c ≤ largePrimeSum t n)
  rw [Nat.card_Ioc, Nat.sub_zero] at hn
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm C x]
  exact mul_le_mul ((Nat.cast_le.mpr hn).trans (Nat.floor_le hx0.le)) hC (exp_pos _).le hx0.le

end TauCeti
