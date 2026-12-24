/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.Basic
import TauCeti.Algebra.BigOperators.Finset.Swap
import TauCeti.Analysis.Convex.Integral
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Jensen's inequality for the logarithm of the average importance weight

For a probability measure `q` and samples `X i` of law `q`, the importance sampling estimate of
the constant `1` is the average `M_k = (1/k) ∑_{i<k} w(X i)` of the importance weights
`w = dp/dq` (`TauCeti.isEstimator_one`). When `q ≪ p`, the weights are positive almost surely, and
Jensen's inequality for the logarithm on the positive reals gives `E log M_k ≤ log E M_k`, where
`E M_k = ∫ w dq ≤ p(univ)`. The samples need not be independent.

## Main results

* `TauCeti.integral_log_isEstimator_one_le_log_integral`: `E log M_k ≤ log ∫ w dq` for `k ≥ 1`.
* `TauCeti.integral_log_isEstimator_one_le_log`: `E log M_k ≤ log p(univ)` for finite `p` and
  `k ≥ 1`.
* `TauCeti.inv_mul_sum_log_isEstimator_swap_le`: pointwise, where the weights of samples
  `ω : ℕ → α` are positive, the average of the logarithms of the `k + 1` leave-one-out averages
  of `k` of the first `k + 1` weights is at most the logarithm of the average of all `k + 1`
  weights; `TauCeti.inv_mul_sum_log_isEstimator_swap_lt` makes it strict when the samples `0`
  and `k` have different weights. The average leaving out the sample `j` is the average of the
  first `k` samples after transposing `j` and `k`.

## References

* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, Theorem 1, proof in Appendix A, part 1, p. 10.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

variable {α Ω : Type*} [MeasurableSpace α] {mΩ : MeasurableSpace Ω} {p q : Measure α}
  [IsProbabilityMeasure q] {P : Measure Ω} {X : ℕ → Ω → α}

/-- **Jensen's inequality for the average weight.** For a σ-finite `p`, a probability measure
`q ≪ p` with `dp/dq` and `log (dp/dq)` integrable under `q`, samples `X i` of law `q` and `k ≥ 1`,
the mean of the logarithm of the average of the importance weights of the first `k` samples is at
most the logarithm of the mean weight `∫ w dq`. The samples need not be independent. -/
theorem integral_log_isEstimator_one_le_log_integral [SigmaFinite p] (hqp : q ≪ p)
    (hX : ∀ i, HasLaw (X i) q P) (hw : Integrable (isWeight p q) q)
    (hlog : Integrable (fun x ↦ Real.log (isWeight p q x)) q) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, Real.log (isEstimator p q (fun _ ↦ 1) X k ω) ∂P ≤ Real.log (∫ x, isWeight p q x ∂q) := by
  have := (hX 0).isProbabilityMeasure
  set M := isEstimator p q (fun _ ↦ 1) X k
  have hM : Integrable M P :=
    ((integrable_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hw).const_mul (k : ℝ)⁻¹).congr
      (ae_of_all _ fun ω ↦ (isEstimator_one p q X k ω).symm)
  -- The mean of `M_k` is the mean weight `∫ w dq`.
  have hmean : ∫ ω, M ω ∂P = ∫ x, isWeight p q x ∂q := by
    have h := integral_inv_mul_sum_comp hX hw k
    rw [inv_mul_cancel₀ (by positivity), one_mul] at h
    simpa only [M, isEstimator_one] using h
  have hMpos : ∀ᵐ ω ∂P, M ω ∈ Set.Ioi 0 := by
    filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
    simp only [M, isEstimator_one, Set.mem_Ioi]
    exact mul_pos (by positivity) (sum_pos (fun i _ ↦ hω i) (nonempty_range_iff.2 (by omega)))
  rw [← hmean]
  exact strictConcaveOn_log_Ioi.concaveOn.le_map_integral_of_isOpen
    (Real.continuousOn_log.mono fun _ hx ↦ (Set.mem_Ioi.1 hx).ne') isOpen_Ioi hMpos hM
    (integrable_log_isEstimator_one hX hlog k)

/-- **The mean logarithm of the average weight lies below the log-mass of the target.** For a
finite `p`, a probability measure `q ≪ p` with `log (dp/dq)` integrable under `q`, samples `X i`
of law `q` and `k ≥ 1`, the mean of the logarithm of the average of the importance weights of the
first `k` samples is at most `log p(univ)`. The samples need not be independent, and the proposal
need not dominate `p`. -/
theorem integral_log_isEstimator_one_le_log [IsFiniteMeasure p] (hqp : q ≪ p)
    (hX : ∀ i, HasLaw (X i) q P) (hlog : Integrable (fun x ↦ Real.log (isWeight p q x)) q)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, Real.log (isEstimator p q (fun _ ↦ 1) X k ω) ∂P ≤ Real.log (p.real Set.univ) := by
  refine (integral_log_isEstimator_one_le_log_integral hqp hX (integrable_isWeight p q) hlog
    hk).trans (Real.log_le_log ?_ ?_)
  · exact (convex_Ioi 0).integral_mem_of_isOpen isOpen_Ioi (ae_isWeight_pos hqp)
      (integrable_isWeight p q)
  · simpa using setIntegral_isWeight_le (p := p) (q := q) (measure_ne_top p Set.univ)

/-! ### Leave-one-out averages -/

omit [IsProbabilityMeasure q] in
/-- The uniform average of the `k + 1` leave-one-out averages of `k` of the first `k + 1` weights
is the average of all `k + 1` weights. The average leaving out the sample `j` is written as the
average of the first `k` samples permuted by the transposition of `j` and `k`. -/
theorem sum_smul_isEstimator_swap {k : ℕ} (hk : 1 ≤ k) (ω : ℕ → α) :
    ∑ j ∈ range (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ •
        isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k (fun i ↦ ω (Equiv.swap j k i)) =
      isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) (k + 1) ω := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [isEstimator_one, smul_eq_mul, ← mul_sum,
    sum_sum_range_swap_eq_nsmul (fun i ↦ isWeight p q (ω i)), nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hk0]

omit [IsProbabilityMeasure q] in
/-- Where the weights are positive, each leave-one-out average of `k ≥ 1` weights is positive. -/
theorem isEstimator_swap_pos {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → α}
    (hω : ∀ i, 0 < isWeight p q (ω i)) (j : ℕ) :
    0 < isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i) := by
  rw [isEstimator_one]
  exact mul_pos (inv_pos.2 (by exact_mod_cast hk))
    (sum_pos (fun i _ ↦ hω _) (nonempty_range_iff.2 (by omega)))

omit [IsProbabilityMeasure q] in
/-- Pointwise Jensen inequality for the leave-one-out averages: where the weights are positive,
the average of the logarithms of the `k + 1` averages of `k` weights that leave out one of the
first `k + 1` samples is at most the logarithm of the average of all `k + 1` weights. -/
theorem inv_mul_sum_log_isEstimator_swap_le {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → α}
    (hω : ∀ i, 0 < isWeight p q (ω i)) :
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (k + 1),
        Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i)) ≤
      Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) (k + 1) ω) := by
  rw [← sum_smul_isEstimator_swap hk, mul_sum]
  exact strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun _ _ ↦ by positivity)
    (by simp [field]) fun j _ ↦ isEstimator_swap_pos hk hω j

omit [IsProbabilityMeasure q] in
/-- The strict form of `inv_mul_sum_log_isEstimator_swap_le`: if moreover the samples `0` and `k`
have different weights, the averages leaving out each of them differ and, `log` being strictly
concave, the inequality is strict. -/
theorem inv_mul_sum_log_isEstimator_swap_lt {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → α}
    (hω : ∀ i, 0 < isWeight p q (ω i)) (hne : isWeight p q (ω 0) ≠ isWeight p q (ω k)) :
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (k + 1),
        Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k fun i ↦ ω (Equiv.swap j k i)) <
      Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) (k + 1) ω) := by
  have hk0 : (k : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  -- The averages leaving out the samples `0` and `k` differ.
  have hdiff : isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k (fun i ↦ ω (Equiv.swap 0 k i)) ≠
      isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k (fun i ↦ ω (Equiv.swap k k i)) := by
    simp only [isEstimator_one]
    rw [sum_range_swap_eq_sub (fun i ↦ isWeight p q (ω i)) (by simp),
      sum_range_swap_eq_sub (fun i ↦ isWeight p q (ω i)) (by simp)]
    intro h
    exact hne (by linarith [mul_left_cancel₀ hk0 h])
  rw [← sum_smul_isEstimator_swap hk, mul_sum]
  exact strictConcaveOn_log_Ioi.lt_map_sum (fun _ _ ↦ by positivity) (by simp [field])
    (fun j _ ↦ isEstimator_swap_pos hk hω j) ⟨0, by simp, k, by simp, hdiff⟩

end TauCeti
