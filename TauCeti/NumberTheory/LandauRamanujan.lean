/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.ArithmeticFunction.HallTenenbaum
import TauCeti.NumberTheory.Chebyshev.Mertens.Progression
import TauCeti.NumberTheory.SumTwoSquares

/-!
# The number of sums of two squares up to `x`

Landau and Ramanujan showed that the number of positive integers up to `x` that are sums of two
squares is asymptotic to a constant times `x / √(log x)`. This file proves the upper bound
`O(x / √(log x))`, uniformly for `x ≥ 2`.

The indicator function of the sums of two squares is multiplicative, and among the primes it is `1`
exactly at `2` and at the primes congruent to `1` modulo `4`. By Mertens' second theorem in this
progression the sum of `1 / p` over these primes up to `x` is `(log log x) / 2 + O(1)`, and the
Hall–Tenenbaum bound for multiplicative functions gives the result.

## Main results

* `TauCeti.exists_card_filter_sq_add_sq_le`: at most `C x / √(log x)` positive integers up to `x`
  are sums of two squares.

## References

* E. Landau, *Über die Einteilung der positiven ganzen Zahlen in vier Klassen nach der Mindestzahl
  der zu ihrer additiven Zusammensetzung erforderlichen Quadrate*, Arch. Math. Phys. (3) 13 (1908),
  305–312.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Theorem III.3.5.
-/

public section

open Finset

namespace TauCeti

open Classical in
/-- The indicator function of the positive sums of two squares. -/
private noncomputable def sumTwoSquaresIndicator : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≠ 0 ∧ ∃ a b : ℕ, n = a ^ 2 + b ^ 2 then 1 else 0, by simp⟩

open Classical in
private theorem sumTwoSquaresIndicator_apply (n : ℕ) :
    sumTwoSquaresIndicator n = if n ≠ 0 ∧ ∃ a b : ℕ, n = a ^ 2 + b ^ 2 then 1 else 0 := rfl

private theorem sumTwoSquaresIndicator_nonneg (n : ℕ) : 0 ≤ sumTwoSquaresIndicator n := by
  rw [sumTwoSquaresIndicator_apply]
  split_ifs <;> norm_num

private theorem sumTwoSquaresIndicator_le_one (n : ℕ) : sumTwoSquaresIndicator n ≤ 1 := by
  rw [sumTwoSquaresIndicator_apply]
  split_ifs <;> norm_num

private theorem isMultiplicative_sumTwoSquaresIndicator :
    sumTwoSquaresIndicator.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2 ⟨?_, fun {m n} hm hn h ↦ ?_⟩
  · rw [sumTwoSquaresIndicator_apply, ite_eq_left ⟨one_ne_zero, 1, 0, by norm_num⟩]
  · simp only [sumTwoSquaresIndicator_apply, ne_eq, mul_eq_zero, hm, hn, or_self, not_false_eq_true,
      true_and, h.mul_eq_sq_add_sq_iff, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl

/-- No prime congruent to `3` modulo `4` is a sum of two squares. -/
private theorem sumTwoSquaresIndicator_eq_zero {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (h1 : (p : ZMod 4) ≠ 1) : sumTwoSquaresIndicator p = 0 := by
  rw [sumTwoSquaresIndicator_apply, ite_eq_right_iff]
  rintro ⟨-, H⟩
  have hmod : p % 4 ≠ 1 := fun h ↦ h1 (by rw [← ZMod.natCast_mod, h, Nat.cast_one])
  have hodd := hp.eq_two_or_odd.resolve_left h2
  have hval := Nat.eq_sq_add_sq_iff.1 H p (Nat.mem_primeFactors.2 ⟨hp, dvd_rfl, hp.ne_zero⟩)
    (by lia)
  rw [Nat.padicValNat_def, Nat.multiplicity_self hp.one_lt] at hval
  exact absurd hval (by decide)

/-- The primes up to `N` that are sums of two squares contribute at most `1 / 2` more to the sum of
reciprocals than the primes congruent to `1` modulo `4`. -/
private theorem sum_primesLE_sumTwoSquaresIndicator_div_le (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, sumTwoSquaresIndicator p / p ≤
      1 / 2 + ∑ p ∈ Nat.primesLE N with ((p : ℕ) : ZMod 4) = 1, (p : ℝ)⁻¹ := by
  have hterm (p : ℕ) (hp : p ∈ Nat.primesLE N) : sumTwoSquaresIndicator p / p ≤
      (if p = 2 then 1 / 2 else 0) + if (p : ZMod 4) = 1 then (p : ℝ)⁻¹ else 0 := by
    have hle : sumTwoSquaresIndicator p / p ≤ (p : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (sumTwoSquaresIndicator_le_one p)
    by_cases h1 : (p : ZMod 4) = 1
    · rw [ite_eq_left h1]
      exact hle.trans (le_add_of_nonneg_left (by split_ifs <;> norm_num))
    by_cases h2 : p = 2
    · subst h2
      rw [ite_eq_left rfl, ite_eq_right h1]
      simpa using hle
    · simp [sumTwoSquaresIndicator_eq_zero (Nat.prime_of_mem_primesLE hp) h2 h1, h1, h2]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_filter (fun p : ℕ ↦ (p : ZMod 4) = 1), sum_ite_eq']
  gcongr
  split_ifs <;> norm_num

/-- **Landau's upper bound for sums of two squares.** There is `C > 0` such that for every real
`x ≥ 2` at most `C x / √(log x)` positive integers up to `x` are sums of two squares. -/
theorem exists_card_filter_sq_add_sq_le [DecidablePred fun n : ℕ ↦ ∃ a b : ℕ, n = a ^ 2 + b ^ 2] :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (#{n ∈ Ioc 0 ⌊x⌋₊ | ∃ a b : ℕ, n = a ^ 2 + b ^ 2} : ℝ) ≤ C * x / √(Real.log x) := by
  obtain ⟨D, hD₀, hD⟩ := exists_pos_sum_Ioc_mul_log_le_mul_exp 1
  obtain ⟨B, C, hBC⟩ :=
    Chebyshev.exists_abs_sum_primesLE_filter_inv_sub_log_log_le (q := 4) isUnit_one
  obtain ⟨K, hK⟩ : ∃ K, K = 1 / 2 + (B + |C| / Real.log 2) := ⟨_, rfl⟩
  refine ⟨D * Real.exp K, by positivity, fun x hx ↦ ?_⟩
  have hlog : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  -- The primes that are sums of two squares have reciprocal sum `(log log x) / 2 + O(1)`.
  have hprimes : ∑ p ∈ Nat.primesLE ⌊x⌋₊, sumTwoSquaresIndicator p / p ≤
      K + Real.log (Real.log x) / 2 := by
    have h := (abs_le.1 (hBC x hx)).2
    have hC : C / Real.log x ≤ |C| / Real.log 2 := by
      gcongr
      exact le_abs_self C
    have htot : Nat.totient 4 = 2 := by decide
    rw [htot, Nat.cast_ofNat] at h
    linarith [sum_primesLE_sumTwoSquaresIndicator_div_le ⌊x⌋₊]
  have hcard : (#{n ∈ Ioc 0 ⌊x⌋₊ | ∃ a b : ℕ, n = a ^ 2 + b ^ 2} : ℝ) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, sumTwoSquaresIndicator n := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    simp [sumTwoSquaresIndicator_apply, (mem_Ioc.1 hn).1.ne']
  have hmain := hD sumTwoSquaresIndicator isMultiplicative_sumTwoSquaresIndicator
    sumTwoSquaresIndicator_nonneg (fun q _ ↦ sumTwoSquaresIndicator_le_one q) x (by linarith)
  have hexp : Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, sumTwoSquaresIndicator p / p) ≤
      Real.exp K * √(Real.log x) := by
    refine (Real.exp_le_exp.2 hprimes).trans_eq ?_
    rw [Real.exp_add, Real.exp_half, Real.exp_log hlog]
  rw [hcard, le_div_iff₀ (Real.sqrt_pos.2 hlog)]
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 hlog)
  calc _ = (∑ n ∈ Ioc 0 ⌊x⌋₊, sumTwoSquaresIndicator n) * Real.log x := by
        rw [mul_assoc, Real.mul_self_sqrt hlog.le]
    _ ≤ D * x * (Real.exp K * √(Real.log x)) :=
        hmain.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    _ = _ := by ring

end TauCeti
