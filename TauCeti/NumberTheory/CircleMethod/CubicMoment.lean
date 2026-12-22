/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.Arcs
public import TauCeti.NumberTheory.CircleMethod.MinorArc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The cubic moment on the minor arcs

For the three-primes problem the contribution from the minor arcs is bounded by the integral
of the cube of the absolute value of the prime exponential sum. With `Q = (log N)^B` and
`2 Q³ ≤ N`, we obtain the following estimates with absolute constants.

* `TauCeti.norm_primeExpSum_le_of_mem_minorArcs` and `TauCeti.iSup_norm_primeExpSum_minorArcs_le`
  bound the sum pointwise and in supremum by `2688 N (log N)^(4 - B/2)`.
* `TauCeti.setIntegral_norm_primeExpSum_pow_three_minorArcs_le` bounds the cubic moment by
  `2688 (log 4) N² (log N)^(5 - B/2)`. Thus choosing `B = 2 A + 10` saves `(log N)^A`
  relative to the main scale `N²`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Chapter 26.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, §19.4.
-/

public section

open MeasureTheory Real

namespace TauCeti

/-- For a positive cutoff with `2 Q³ ≤ N`, the minor arcs save a factor of `√Q` over the
scale `N (log N)⁴` in Vinogradov's estimate. -/
theorem norm_primeExpSum_le_div_sqrt_of_mem_minorArcs {N : ℕ} {Q α : ℝ} (hQ : 0 < Q)
    (hN : 2 * Q ^ 3 ≤ N) (hα : α ∈ minorArcs N Q) :
    ‖primeExpSum N α‖ ≤ 2688 * ((N : ℝ) / √Q) * log N ^ 4 := by
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.cast_pos.mp hN0)
  obtain ⟨q, a, hq, hqN, ha, he⟩ : ∃ (q : ℕ) (a : ℤ), Q < q ∧ (q : ℝ) ≤ N / Q ∧
      Int.gcd a q = 1 ∧ |α - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
    rcases le_or_gt 1 Q with h | h
    · have hpow : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ h (by decide)
      exact exists_abs_sub_div_le_of_mem_minorArcs h ((by gcongr : 2 * Q ^ 2 ≤ 2 * Q ^ 3).trans
        hN) hα
    -- For Q < 1 no denominator is excluded, so take the nearest integer.
    · refine ⟨1, round α, by simpa, ?_, by simp, ?_⟩
      · simpa using (one_le_div hQ).2 (h.le.trans hN1)
      · simpa using (abs_sub_round α).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hq1 : 1 ≤ q := Nat.cast_pos.mp (hQ.trans hq)
  have h₁ : (N : ℝ) / √q ≤ N / √Q := by gcongr
  -- Q³ ≤ N gives √Q ≤ N^(1/6), enough to absorb the middle term N^(4/5).
  have h₂ : (N : ℝ) ^ (4 / 5 : ℝ) ≤ N / √Q := by
    rw [le_div_iff₀ (by positivity)]
    have hs : √Q ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
      calc √Q = (Q ^ 3) ^ (1 / 6 : ℝ) := by
              rw [sqrt_eq_rpow, ← rpow_natCast_mul hQ.le]
              norm_num
        _ ≤ _ := rpow_le_rpow (by positivity) (by linarith [pow_pos hQ 3]) (by norm_num)
    calc _ ≤ (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ N := by rw [← rpow_add hN0]; exact rpow_le_self_of_one_le hN1 (by norm_num)
  have h₃ : √(N * q) ≤ (N : ℝ) / √Q := by
    calc _ ≤ √((N : ℝ) * (N / Q)) := by gcongr
      _ = _ := by rw [← mul_div_assoc, ← sq, sqrt_div (by positivity), sqrt_sq hN0.le]
  refine (norm_primeExpSum_le_mul hq1 ha he).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Pointwise bound on the minor arcs with logarithmic cutoff, uniform in the exponent. -/
theorem norm_primeExpSum_le_of_mem_minorArcs {N : ℕ} {B α : ℝ}
    (hN : 2 * (log N ^ B) ^ 3 ≤ N) (hα : α ∈ minorArcs N (log N ^ B)) :
    ‖primeExpSum N α‖ ≤ 2688 * N * log N ^ (4 - B / 2) := by
  rcases lt_or_ge N 2 with h | h
  · interval_cases N <;> simp only [primeExpSum_zero_left, primeExpSum_one_left, norm_zero] <;>
      positivity
  have hL : 0 < log N := log_pos (by exact_mod_cast (by omega : 1 < N))
  refine (norm_primeExpSum_le_div_sqrt_of_mem_minorArcs (by positivity) hN hα).trans_eq ?_
  rw [sqrt_eq_rpow, ← rpow_mul hL.le, rpow_sub hL, rpow_ofNat, ← mul_one_div B 2]
  ring

/-- Supremum bound for the prime exponential sum on the minor arcs. -/
theorem iSup_norm_primeExpSum_minorArcs_le {N : ℕ} {B : ℝ} (hN : 2 * (log N ^ B) ^ 3 ≤ N) :
    ⨆ α ∈ minorArcs N (log N ^ B), ‖primeExpSum N α‖ ≤ 2688 * N * log N ^ (4 - B / 2) := by
  exact Real.iSup_le (fun _ ↦ Real.iSup_le (norm_primeExpSum_le_of_mem_minorArcs hN)
    (by positivity)) (by positivity)

/-- The absolute cubic moment on the minor arcs, with the Parseval factor `log 4`. -/
theorem setIntegral_norm_primeExpSum_pow_three_minorArcs_le {N : ℕ} {B : ℝ}
    (hN : 2 * (log N ^ B) ^ 3 ≤ N) :
    ∫ α in minorArcs N (log N ^ B), ‖primeExpSum N α‖ ^ 3 ≤
      2688 * log 4 * (N : ℝ) ^ 2 * log N ^ (5 - B / 2) := by
  let Q := log N ^ B
  let M := 2688 * N * log N ^ (4 - B / 2)
  have hM : 0 ≤ M := by unfold M; positivity
  have hi (k : ℕ) : IntegrableOn (fun α ↦ ‖primeExpSum N α‖ ^ k) (arcInterval N Q) := by
    rw [arcInterval_eq_Icc]
    exact ((continuous_primeExpSum N).norm.pow k).integrableOn_Icc
  have hp : Function.Periodic (fun α ↦ ‖primeExpSum N α‖ ^ 2) 1 :=
    fun α ↦ by simp only [primeExpSum_periodic N α]
  calc
    _ ≤ ∫ α in minorArcs N Q, M * ‖primeExpSum N α‖ ^ 2 := by
      refine setIntegral_mono_on ((hi 3).mono_set minorArcs_subset_arcInterval)
        (((hi 2).mono_set minorArcs_subset_arcInterval).const_mul M) measurableSet_minorArcs
        fun α hα ↦ ?_
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (norm_primeExpSum_le_of_mem_minorArcs hN hα)
        (sq_nonneg _)
    _ ≤ M * ∫ α in arcInterval N Q, ‖primeExpSum N α‖ ^ 2 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hi 2)
        (ae_of_all _ fun _ ↦ sq_nonneg _) minorArcs_subset_arcInterval.eventuallySubset) hM
    _ = M * ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 := by
      rw [arcInterval_eq_Icc, integral_Icc_eq_integral_Ioc, add_comm 1,
        ← intervalIntegral.integral_of_le (by linarith), hp.intervalIntegral_add_eq _ 0, zero_add]
    _ ≤ M * (log 4 * N * log N) :=
      mul_le_mul_of_nonneg_left (integral_norm_sq_primeExpSum_le N) hM
    _ ≤ _ := by
      rcases (log_natCast_nonneg N).eq_or_lt with hL | hL
      · rw [← hL, mul_zero, mul_zero]
        positivity
      rw [show 5 - B / 2 = 4 - B / 2 + 1 by ring, rpow_add_one hL.ne']
      apply le_of_eq
      unfold M
      ring

end TauCeti
