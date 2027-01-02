/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.SquarefreeTotientSum.Weighted
public import TauCeti.NumberTheory.AbelSummation.Basic

/-!
# Lower bounds for the weighted sieve diagonal

Abel summation converts a lower bound `S(t) ≥ log t + A` for the squarefree
reciprocal-totient sum into a lower bound for Montgomery–Vaughan's weighted diagonal
`weightedSieveDiagonal 1 Q N`. The lower bound is needed only between a positive
cutoff `z` and `Q`; the nonnegative contribution below `z` is retained in the Abel
identity and then discarded.

The resulting expression is explicit in `z`, `Q`, `N`, and `A`. At `z = 6`,
`A = 1.07`, and `3 Q² ≤ 2 N`, it has the form used in the large-range proof of
the Brun–Titchmarsh inequality.

## References

* H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973),
  Theorem 2 and Lemma 7.
* H. L. Montgomery, *The analytic principle of the large sieve*, Bull. Amer.
  Math. Soc. 84 (1978), §8.
-/

public section

open Finset MeasureTheory Real
open scoped ArithmeticFunction.Moebius Nat

namespace TauCeti

/-- Abel's identity for the normalized weighted sieve diagonal. The integral has
a nonnegative integrand, so lower bounds for its partial sums give lower bounds
for the diagonal. -/
theorem mul_weightedSieveDiagonal_eq_add_integral (Q N : ℕ) :
    (N : ℝ) * weightedSieveDiagonal 1 Q N =
      N / (N + 3 / 2 * Q * Q) *
        (∑ n ∈ Icc 1 Q, (μ n : ℝ) ^ 2 / φ n) +
      ∫ t in (0 : ℝ)..Q, (N * (3 / 2 * Q) / (N + 3 / 2 * Q * t) ^ 2) *
        (∑ n ∈ Icc 1 ⌊t⌋₊, (μ n : ℝ) ^ 2 / φ n) := by
  by_cases hN : N = 0
  · simp [hN]
  have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Q) :
      HasDerivAt (fun t : ℝ ↦ N / (N + 3 / 2 * Q * t))
        (-(N * (3 / 2 * Q) / (N + 3 / 2 * Q * t) ^ 2)) t := by
    have ht0 := ht.1
    convert (hasDerivAt_const t (N : ℝ)).div
      ((hasDerivAt_const t (N : ℝ)).add
        ((hasDerivAt_id t).const_mul ((3 : ℝ) / 2 * Q)))
      (by positivity : (N : ℝ) + 3 / 2 * Q * t ≠ 0) using 1
    · ext u
      simp only [Pi.div_apply, Pi.add_apply, id_eq]
    · dsimp
      ring
  have hc : ContinuousOn (fun t : ℝ ↦ -(N * (3 / 2 * Q) /
      (N + 3 / 2 * Q * t) ^ 2)) (Set.Icc 0 Q) := by
    fun_prop (disch := intro t ht; have := ht.1; positivity)
  have h := sum_mul_eq_sub_sub_integral_mul_of_hasDerivAt
    (fun n ↦ (μ n : ℝ) ^ 2 / φ n) (Nat.cast_nonneg Q)
    (by fun_prop (disch := intro t ht; have := ht.1; positivity))
    (fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg Q)).mpr
      hc.integrableOn_Icc)
  simp only [Nat.floor_zero, Nat.floor_natCast] at h
  simp_rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
    ← Icc_add_one_left_eq_Ioc, zero_add] at h
  simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_pow two_ne_zero, zero_div,
    zero_add, mul_zero, add_zero, Icc_eq_empty_of_lt (by omega : 0 < 1), sum_empty,
    sub_zero, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at h
  rw [weightedSieveDiagonal_one, mul_sum]
  convert h using 1
  · apply sum_congr rfl
    intro n _
    ring

private theorem diagonal_log_model (Q N : ℕ) {z : ℝ}
    (hz : 0 < z) (hzQ : z ≤ Q) (A : ℝ) :
    N / (N + 3 / 2 * Q * Q) * (log Q + A) +
      (∫ t in z..(Q : ℝ), (N * (3 / 2 * Q) / (N + 3 / 2 * Q * t) ^ 2) * (log t + A)) =
      N / (N + 3 / 2 * Q * z) * (log z + A) + log (Q / z) -
        log ((N + 3 / 2 * Q * Q) / (N + 3 / 2 * Q * z)) := by
  have hQ : (0 : ℝ) < Q := hz.trans_le hzQ
  let F := fun t : ℝ ↦ N / (N + 3 / 2 * Q * t) * (log t + A) - log t +
    log (N + 3 / 2 * Q * t)
  have hd (t : ℝ) (ht : t ∈ Set.uIcc z (Q : ℝ)) :
      HasDerivAt F (-((N * (3 / 2 * Q) / (N + 3 / 2 * Q * t) ^ 2) * (log t + A))) t := by
    have ht0 : 0 < t := hz.trans_le ((Set.uIcc_of_le hzQ ▸ ht).1)
    have hden : (N : ℝ) + 3 / 2 * Q * t ≠ 0 := by positivity
    have hdD := (hasDerivAt_const t (N : ℝ)).add
      ((hasDerivAt_id t).const_mul ((3 : ℝ) / 2 * Q))
    convert (((hasDerivAt_const t (N : ℝ)).div hdD hden).mul
      ((hasDerivAt_log ht0.ne').add_const A)).sub (hasDerivAt_log ht0.ne') |>.add
      (hdD.log hden) using 1
    · ext u
      simp [F, Pi.div_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    · dsimp
      field_simp
      ring
  have hi : IntervalIntegrable
      (fun t : ℝ ↦ -((N * (3 / 2 * Q) / (N + 3 / 2 * Q * t) ^ 2) * (log t + A)))
      volume z Q := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hzQ]
    fun_prop (disch := intro t ht; have ht0 := hz.trans_le ht.1; positivity)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_neg] at h
  rw [log_div hQ.ne' hz.ne', log_div (by positivity) (by positivity)]
  dsimp [F] at h
  linarith

/-- A logarithmic lower bound for the unweighted squarefree reciprocal-totient sum
on `[z, Q]` gives an explicit lower bound for the weighted sieve diagonal.
No sign assumption on the additive constant `A` is required. -/
theorem le_mul_weightedSieveDiagonal_of_log_le {Q N : ℕ} {z A : ℝ}
    (hz : 0 < z) (hzQ : z ≤ Q)
    (hS : ∀ t ∈ Set.Icc z (Q : ℝ), log t + A ≤
      ∑ n ∈ Icc 1 ⌊t⌋₊, (μ n : ℝ) ^ 2 / φ n) :
    N / (N + 3 / 2 * Q * z) * (log z + A) + log (Q / z) -
      log ((N + 3 / 2 * Q * Q) / (N + 3 / 2 * Q * z)) ≤
        (N : ℝ) * weightedSieveDiagonal 1 Q N := by
  by_cases hN : N = 0
  · have h := diagonal_log_model Q N hz hzQ A
    simpa [hN] using h.symm.le
  have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  let K := fun t : ℝ ↦ N * (3 / 2 * Q) / (N + 3 / 2 * Q * t) ^ 2
  let S := fun t : ℝ ↦ ∑ n ∈ Icc 1 ⌊t⌋₊, (μ n : ℝ) ^ 2 / φ n
  have hK : ContinuousOn K (Set.Icc 0 Q) := by
    fun_prop (disch := intro t ht; have := ht.1; positivity)
  have hKS : IntervalIntegrable (fun t ↦ K t * S t) volume 0 Q := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg Q)).mpr
    exact integrableOn_mul_sum_Icc _ le_rfl hK.integrableOn_Icc
  have hsub : Set.uIcc z (Q : ℝ) ⊆ Set.uIcc 0 (Q : ℝ) := by
    rw [Set.uIcc_of_le hzQ, Set.uIcc_of_le (Nat.cast_nonneg Q)]
    exact Set.Icc_subset_Icc_left hz.le
  have hmodel : IntervalIntegrable (fun t ↦ K t * (log t + A)) volume z Q := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hzQ]
    exact (hK.mono (Set.Icc_subset_Icc_left hz.le)).mul
      ((continuousOn_log.mono (fun t (ht : t ∈ Set.Icc z (Q : ℝ)) ↦
        (hz.trans_le ht.1).ne')).add continuousOn_const)
  have hInt := intervalIntegral.integral_mono_on hzQ hmodel (hKS.mono_set hsub)
    (fun t ht ↦ mul_le_mul_of_nonneg_left (hS t ht) (by dsimp [K]; positivity))
  have hzero : 0 ≤ ∫ t in (0 : ℝ)..z, K t * S t := by
    apply intervalIntegral.integral_nonneg hz.le
    intro t _
    exact mul_nonneg (by dsimp [K]; positivity) (sum_nonneg fun _ _ ↦ by positivity)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hKS.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le (hz.le.trans hzQ)]
      exact ⟨hz.le, hzQ⟩)))
    (hKS.mono_set hsub)
  have hend := mul_le_mul_of_nonneg_left (hS Q ⟨hzQ, le_rfl⟩)
    (by positivity : (0 : ℝ) ≤ N / (N + 3 / 2 * Q * Q))
  rw [Nat.floor_natCast] at hend
  rw [mul_weightedSieveDiagonal_eq_add_integral Q N, ← diagonal_log_model Q N hz hzQ A]
  dsimp [K, S] at hInt hzero hsplit
  linarith

/-- The weighted diagonal estimate at cutoff `6`, with an arbitrary additive
constant in the unweighted bound. At `A = 1.07` this is Montgomery–Vaughan's
estimate. The restriction `3 Q² ≤ 2 N` allows any integral cutoff at or below
`√(2 N / 3)`. -/
theorem le_mul_weightedSieveDiagonal_six_of_log_le {Q N : ℕ} {A : ℝ} (hQ : 6 ≤ Q)
    (hQN : 3 * (Q : ℝ) ^ 2 ≤ 2 * N)
    (hS : ∀ t ∈ Set.Icc (6 : ℝ) Q, log t + A ≤
      ∑ n ∈ Icc 1 ⌊t⌋₊, (μ n : ℝ) ^ 2 / φ n) :
    (log 6 + A) / (1 + 9 * Q / N) + log (1 + 9 * Q / N) + log (Q / 12) ≤
      (N : ℝ) * weightedSieveDiagonal 1 Q N := by
  have hQ' : (6 : ℝ) ≤ Q := by exact_mod_cast hQ
  have : (0 : ℝ) < Q := by linarith
  have hN : (0 : ℝ) < N := by nlinarith
  have hden : (0 : ℝ) < N + 9 * Q := by positivity
  have h := le_mul_weightedSieveDiagonal_of_log_le (N := N) (by norm_num : (0 : ℝ) < 6) hQ' hS
  have hlog : log ((N + 3 / 2 * Q * Q) / (N + 3 / 2 * Q * 6)) ≤
      log (2 * N / (N + 9 * Q)) := by
    apply log_le_log (by positivity)
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    nlinarith
  have hrat : (N : ℝ) / (N + 3 / 2 * Q * 6) = (1 + 9 * (Q : ℝ) / N)⁻¹ := by
    field_simp
    ring
  have hlograt : log (2 * N / (N + 9 * Q)) = log 2 - log (1 + 9 * Q / N) := by
    rw [← log_div (by norm_num) (by positivity)]
    congr 1
    field_simp
  have hlogQ : log ((Q : ℝ) / 6) - log 2 = log (Q / 12) := by
    rw [← log_div (by positivity) (by norm_num)]
    congr 1
    ring
  rw [hrat] at h
  rw [hlograt] at hlog
  rw [div_eq_mul_inv, mul_comm (log 6 + A)]
  linarith

end TauCeti
