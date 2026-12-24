/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.Basic
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Jensen's inequality for the logarithm of the average importance weight

For a probability measure `q` and samples `X i` of law `q`, the importance sampling estimate of
the constant `1` is the average `M_k = (1/k) ∑_{i<k} w(X i)` of the importance weights
`w = dp/dq` (`TauCeti.isEstimator_one`). When `q ≪ p`, the weights are positive almost surely, and
Jensen's inequality for the logarithm on the positive reals gives `E log M_k ≤ log E M_k`, where
`E M_k = ∫ w dq ≤ p(univ)`. The samples need not be independent.

When moreover `p ≪ q` and the samples are pairwise independent, `E log M_k` converges to
`log p(univ)`. By the strong law of large numbers, `M_k → p(univ)` and the average
`A_k = (1/k) ∑_{i<k} log w(X i)` tends to `∫ log w dq` almost surely. The gap `log M_k - A_k` is
nonnegative by Jensen's inequality for the logarithm, so Fatou's lemma gives
`liminf (E log M_k - ∫ log w dq) ≥ log p(univ) - ∫ log w dq`; the upper bound is the inequality
above.

## Main results

* `TauCeti.integral_log_isEstimator_one_le_log_integral`: `E log M_k ≤ log ∫ w dq` for `k ≥ 1`.
* `TauCeti.integral_log_isEstimator_one_le_log`: `E log M_k ≤ log p(univ)` for finite `p` and
  `k ≥ 1`.
* `TauCeti.tendsto_integral_log_isEstimator_one`: `E log M_k → log p(univ)` for finite `p`,
  `p ≪ q` and pairwise independent samples.

## References

* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, Theorem 1, proof in Appendix A, parts 1 and 3, p. 10.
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

/-- By the strong law of large numbers, the gap `log M_k - (1/k) ∑_{i<k} log w(X i)` between the
logarithm of the average weight and the average log-weight tends almost surely to
`log p(univ) - ∫ log w dq`. -/
private theorem ae_tendsto_log_isEstimator_one_sub [IsFiniteMeasure p] (hpq : p ≪ q)
    (hqp : q ≪ p) (hX : ∀ i, HasLaw (X i) q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hlog : Integrable (fun x ↦ Real.log (isWeight p q x)) q) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ Real.log (isEstimator p q (fun _ ↦ 1) X k ω) -
        (k : ℝ)⁻¹ * ∑ i ∈ range k, Real.log (isWeight p q (X i ω))) atTop
      (𝓝 (Real.log (p.real Set.univ) - ∫ x, Real.log (isWeight p q x) ∂q)) := by
  have : NeZero p :=
    ⟨Measure.measure_univ_pos.1 (hqp.pos_mono (Measure.measure_univ_pos.2 (NeZero.ne q)))⟩
  set ℓ : α → ℝ := fun x ↦ Real.log (isWeight p q x)
  have hM : ∀ᵐ ω ∂P, Tendsto (fun k ↦ isEstimator p q (fun _ ↦ 1) X k ω) atTop
      (𝓝 (p.real Set.univ)) := by
    simpa using ae_tendsto_isEstimator (f := fun _ ↦ (1 : ℝ)) hX hindep (integrable_const 1)
      (by simpa using hpq)
  have hℓm (i : ℕ) : AEMeasurable ℓ (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact hlog.aemeasurable
  have hA := strong_law_ae (fun i ↦ ℓ ∘ X i) ((hX 0).integrable_comp hlog)
    (fun i j hij ↦ (hindep hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable (hℓm i) (hℓm j))
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hℓm i))
  rw [(hX 0).integral_comp hlog.aestronglyMeasurable] at hA
  filter_upwards [hM, hA] with ω hMω hAω
  simpa only [smul_eq_mul, Function.comp_apply] using
    ((Real.continuousAt_log measureReal_univ_ne_zero).tendsto.comp hMω).sub hAω

/-- **The mean logarithm of the average weight tends to the log-mass of the target.** For a
finite `p` and a probability measure `q` with `p ≪ q`, `q ≪ p` and `log (dp/dq)` integrable
under `q`, and pairwise independent samples `X i` of law `q`, the mean of the logarithm of the
average of the importance weights of the first `k` samples tends to `log p(univ)`.

The hypothesis `p ≪ q` cannot be dropped: for `q = δ₀` and `p = δ₀ + δ₁` on `{0, 1}` every
average weight is `1`, so the means are `0`, while `log p(univ) = log 2`. -/
theorem tendsto_integral_log_isEstimator_one [IsFiniteMeasure p] (hpq : p ≪ q) (hqp : q ≪ p)
    (hX : ∀ i, HasLaw (X i) q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hlog : Integrable (fun x ↦ Real.log (isWeight p q x)) q) :
    Tendsto (fun k ↦ ∫ ω, Real.log (isEstimator p q (fun _ ↦ 1) X k ω) ∂P) atTop
      (𝓝 (Real.log (p.real Set.univ))) := by
  have := (hX 0).isProbabilityMeasure
  set ℓ : α → ℝ := fun x ↦ Real.log (isWeight p q x)
  set M : ℕ → Ω → ℝ := isEstimator p q (fun _ ↦ 1) X
  set A : ℕ → Ω → ℝ := fun k ω ↦ (k : ℝ)⁻¹ * ∑ i ∈ range k, ℓ (X i ω)
  have hIntA (k : ℕ) : Integrable (A k) P :=
    (integrable_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hlog).const_mul _
  have hIntM := integrable_log_isEstimator_one hX hlog
  -- Jensen: the gap `log M_k - A_k` is nonnegative where the weights are positive.
  have hgap {k : ℕ} (hk : k ≠ 0) : 0 ≤ᵐ[P] fun ω ↦ Real.log (M k ω) - A k ω := by
    filter_upwards [ae_forall_isWeight_pos hqp hX] with ω hω
    have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range k)
      (w := fun _ ↦ (k : ℝ)⁻¹) (p := fun i ↦ isWeight p q (X i ω))
      (fun _ _ ↦ by positivity) (by simp [hk]) (fun i _ ↦ hω i)
    simp only [smul_eq_mul, ← mul_sum] at hJ
    simpa [M, A, ℓ, isEstimator_one] using hJ
  have hEA {k : ℕ} (hk : k ≠ 0) : ∫ ω, A k ω ∂P = ∫ x, ℓ x ∂q := by
    rw [integral_inv_mul_sum_comp hX hlog k, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk), one_mul]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- Lower bound: if `E log M_k ≤ a` frequently, Fatou's lemma for the gaps gives
    -- `log p(univ) ≤ a`.
    by_contra h
    have hle := integral_le_of_tendsto_of_integral_le (l := atTop)
      (F := fun k ω ↦ Real.log (M k ω) - A k ω)
      (G := fun _ ↦ Real.log (p.real Set.univ) - ∫ x, ℓ x ∂q) (D := a - ∫ x, ℓ x ∂q)
      (.of_forall fun k ↦ (hIntM k).sub (hIntA k))
      ((eventually_ne_atTop 0).mono fun _ hk ↦ hgap hk)
      (ae_tendsto_log_isEstimator_one_sub hpq hqp hX hindep hlog)
      ((not_eventually.1 h).and_eventually (eventually_ne_atTop 0) |>.mono fun k ⟨hk, hk0⟩ ↦ by
        rw [integral_sub (hIntM k) (hIntA k), hEA hk0]
        linarith [not_lt.1 hk])
    simp only [integral_const, probReal_univ, one_smul] at hle
    linarith
  · -- Upper bound: `E log M_k ≤ log p(univ)` for every `k ≥ 1`.
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (integral_log_isEstimator_one_le_log hqp hX hlog hk).trans_lt hb

end TauCeti
