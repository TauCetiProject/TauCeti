/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.Basic
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.StrongLaw

/-!
# The logarithm of the average importance weight

For a probability measure `q` and samples `X i` of law `q`, the importance sampling estimate of
the constant `1` is the average `M_k = (1/k) ∑_{i<k} w(X i)` of the importance weights
`w = dp/dq` (`TauCeti.isEstimator_one`). When `q ≪ p`, the weights are positive almost surely, and
Jensen's inequality for the logarithm on the positive reals gives `E log M_k ≤ log E M_k`, where
`E M_k = ∫ w dq ≤ p(univ)`. The samples need not be independent.

For pairwise independent samples the bound is attained in the limit: if `w` and `log w` are
`q`-integrable, then `E log M_k → log ∫ w dq` as `k → ∞`. By the strong law, `M_k → ∫ w dq` and the
average `A_k` of the `log w(X i)` tends to `∫ log w dq` almost surely. The gap `log M_k - A_k` is
nonnegative by Jensen's inequality, and Fatou's lemma, in the truncated form
`TauCeti.tendsto_integral_min_of_tendsto_ae`, bounds the limit of its means from below by
`log ∫ w dq - ∫ log w dq`. As `E A_k = ∫ log w dq`, this is the missing lower bound.

## Main results

* `TauCeti.integral_log_isEstimator_one_le_log_integral`: `E log M_k ≤ log ∫ w dq` for `k ≥ 1`.
* `TauCeti.integral_log_isEstimator_one_le_log`: `E log M_k ≤ log p(univ)` for finite `p` and
  `k ≥ 1`.
* `TauCeti.tendsto_integral_log_isEstimator_one`: `E log M_k → log ∫ w dq` for pairwise
  independent samples.

## References

* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, Theorem 1, proof in Appendix A, parts 1 and 3, p. 10. Their part 3
  assumes a bounded weight instead of an integrable logarithm, and passes from almost sure
  convergence of `M_k` to convergence of `E log M_k` without a domination step; the lower bound
  here supplies that step by Fatou's lemma.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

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

/-- **The mean logarithm of the average weight converges.** For a σ-finite `p`, a probability
measure `q ≪ p` with `dp/dq` and `log (dp/dq)` integrable under `q`, and pairwise independent
samples `X i` of law `q`, the mean of the logarithm of the average of the importance weights of the
first `k` samples converges to the logarithm of the mean weight `∫ w dq` as `k → ∞`. -/
theorem tendsto_integral_log_isEstimator_one [SigmaFinite p] (hqp : q ≪ p)
    (hX : ∀ i, HasLaw (X i) q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hw : Integrable (isWeight p q) q)
    (hlog : Integrable (fun x ↦ Real.log (isWeight p q x)) q) :
    Tendsto (fun k ↦ ∫ ω, Real.log (isEstimator p q (fun _ ↦ 1) X k ω) ∂P) atTop
      (𝓝 (Real.log (∫ x, isWeight p q x ∂q))) := by
  have := (hX 0).isProbabilityMeasure
  set c := ∫ x, isWeight p q x ∂q
  set m := ∫ x, Real.log (isWeight p q x) ∂q
  set L := fun k ↦ ∫ ω, Real.log (isEstimator p q (fun _ ↦ 1) X k ω) ∂P
  -- `A k` is the average of the logarithms of the first `k` weights, `D k = log M_k - A k`.
  set A : ℕ → Ω → ℝ := fun k ω ↦ (k : ℝ)⁻¹ * ∑ i ∈ range k, Real.log (isWeight p q (X i ω))
  set D : ℕ → Ω → ℝ := fun k ω ↦ Real.log (isEstimator p q (fun _ ↦ 1) X k ω) - A k ω
  have hc : 0 < c := (convex_Ioi 0).integral_mem_of_isOpen isOpen_Ioi (ae_isWeight_pos hqp) hw
  have hAint (k : ℕ) : Integrable (A k) P :=
    (integrable_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hlog).const_mul _
  have hDint (k : ℕ) : Integrable (D k) P :=
    (integrable_log_isEstimator_one hX hlog k).sub (hAint k)
  -- By the strong law, `M_k → c` and `A k → m` almost surely, so `D k → log c - m`.
  have hDlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ D k ω) atTop (𝓝 (Real.log c - m)) := by
    filter_upwards [ae_tendsto_sampleMean_of_pairwise_indepFun hX hindep hw,
      ae_tendsto_sampleMean_of_pairwise_indepFun hX hindep hlog] with ω hM hA
    simp only [smul_eq_mul] at hM hA
    simp only [D, A, isEstimator_one]
    exact ((Real.continuousAt_log hc.ne').tendsto.comp hM).sub hA
  -- By Jensen's inequality, `D k ≥ 0` almost surely for `k ≥ 1`.
  have hD0 (k : ℕ) (hk : 1 ≤ k) : ∀ᵐ ω ∂P, 0 ≤ D k ω := by
    filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range k)
      (w := fun _ ↦ (k : ℝ)⁻¹) (p := fun i ↦ isWeight p q (X i ω))
      (fun _ _ ↦ (inv_pos.2 hk0).le) (by simp [hk0.ne']) fun i _ ↦ hω i
    simpa only [D, A, isEstimator_one, sub_nonneg, smul_eq_mul, ← mul_sum] using hJ
  -- By Fatou's lemma in its truncated form, `∫ min (D k) (log c - m) → log c - m`.
  have hFint (k : ℕ) : Integrable (fun ω ↦ min (D k ω) (Real.log c - m)) P :=
    (hDint k).inf (integrable_const _)
  have hF := tendsto_integral_min_of_tendsto_ae (μ := P)
    (Eventually.of_forall fun k ↦ (hDint k).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono hD0) (integrable_const (Real.log c - m)) hDlim
  simp only [integral_const, probReal_univ, one_smul] at hF
  -- `L k = ∫ D k + m` lies between `∫ min (D k) (log c - m) + m` and `log c`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hF.add_const m)
    tendsto_const_nhds ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    ((eventually_ge_atTop 1).mono fun k hk ↦
      integral_log_isEstimator_one_le_log_integral hqp hX hw hlog hk)
  have hLD : L k = ∫ ω, D k ω ∂P + m := by
    have hmean := integral_inv_mul_sum_comp hX hlog k
    rw [inv_mul_cancel₀ (by positivity), one_mul] at hmean
    simp only [L, D, integral_sub (integrable_log_isEstimator_one hX hlog k) (hAint k), A, hmean]
    exact (sub_add_cancel _ _).symm
  rw [hLD]
  exact add_le_add_left (integral_mono (hFint k) (hDint k) fun ω ↦ min_le_left _ _) m

end TauCeti
