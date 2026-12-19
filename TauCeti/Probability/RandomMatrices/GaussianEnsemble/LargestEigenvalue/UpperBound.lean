/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.Weak
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.LowerBound
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
import TauCeti.Probability.Distributions.BetaGas.Dilation
import TauCeti.Probability.Distributions.BetaGas.OneParticle
import TauCeti.Probability.Distributions.BetaGas.Semicircle
import TauCeti.Probability.Distributions.Semicircle.LogPotential

/-!
# The upper bound of the largest-eigenvalue large deviations of the Gaussian beta gas

For the Gaussian beta gas of `N` particles, with weight
`exp (-(β N / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ|^β`, the largest particle satisfies a large deviation
principle at speed `N` with rate `J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt` for `x ≥ 2` and `+∞` below
`2` (Anderson–Guionnet–Zeitouni, Theorem 2.6.6). This file proves the upper bound of that
principle in its local form, the hypothesis `hupper` of
`TauCeti.Probability.hasWeakLDP_of_forall_nhds`, and the limit of the normalized ratio of partition
functions on which both bounds rest (their Lemma 2.6.7), for every `β > 0`. The inputs are that
the largest particle tends to the edge `2` in probability and that it is exponentially tight at
speed `N`; for `β = 1` and `β = 2` both are theorems about the Gaussian orthogonal and unitary
ensembles.

The proof is that of Anderson, Guionnet and Zeitouni. Split one particle `t` off the gas of
`N = n + 1` particles (`TauCeti.Probability.betaGasMeasure_sq_div_two_setOf_zero_mem_tail_mem`).
If `t` lies within `δ` of `t₀` and the other particles `yⱼ` lie in `[-R, R]` after the dilation by
`c = √(n / (n + 1))`, then `|t - c yⱼ| ≤ max (|t₀ - yⱼ|, ρ) (1 + 2 δ / ρ)` for large `n`. The
empirical measure of the `yⱼ` concentrates on the semicircle law `σ` at speed `n²`
(`TauCeti.Probability.exists_eventually_betaGasMeasure_sq_div_two_setOf_sum_le_le`), so outside an
event of probability `exp (-κ n²)` the interaction `∏ⱼ |t - c yⱼ|^β` is at most
`exp (β n (∫ log (max (|t₀ - u|, ρ)) dσ(u) + o(1)))`, and the truncated potential tends to
`∫ log |t₀ - u| dσ(u)` as `ρ ↓ 0` (`MeasureTheory.Measure.tendsto_integral_log_max_abs_sub`).
Together with the confinement `exp (-(β N / 4) t²)` this bounds
the probability that one particle lies near `t₀` while the others lie in `[-R, R]` by
`(Z' / Z) exp (N (β ∫ log |t₀ - u| dσ(u) - (β / 4) t₀² + o(1)))`
(`TauCeti.Probability.exists_eventually_betaGasMeasure_sq_div_two_setOf_zero_mem_ball_le`).

Since `β ∫ log |t - u| dσ(u) - (β / 4) t² ≤ -β / 2` for every `t`, covering `[-3, 3]` by finitely
many such neighbourhoods shows that `N⁻¹ log (Z' / Z) ≥ β / 2 - o(1)`; the lower bound of the
principle gives the converse inequality
(`TauCeti.Probability.eventually_log_betaGasPartitionFunction_div_le`), so the ratio tends to
`β / 2` (`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`). At `t₀ = x > 2`
the bound becomes `exp (-N J_β(x) + o(N))`, after splitting off the event that some particle
lies below `-M`, which by the symmetry `x ↦ -x` of the gas is as likely as the largest particle
exceeding `M`, and so is negligible by exponential tightness.

## Main results

* `TauCeti.Probability.exists_eventually_betaGasMeasure_sq_div_two_setOf_zero_mem_ball_le`: the
  upper bound for one particle near `t₀` while the others lie in `[-R, R]`.
* `TauCeti.Probability.eventually_le_log_betaGasPartitionFunction_div`: the lower half of the
  limit of the ratio of partition functions.
* `TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`: the normalized ratio
  of partition functions tends to `β / 2` (Anderson–Guionnet–Zeitouni, Lemma 2.6.7).
* `TauCeti.Probability.iInf_limsup_log_map_iSup_betaGasMeasure_sq_div_two_le`: the local upper
  bound of the large deviations of the largest particle.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.2, Theorem 2.6.6 and Lemma 2.6.7.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {β : ℝ}

/-! ### The interaction of one particle with the others -/

/-- A particle `t` with `|t - t₀| + |y - c y| ≤ 2 δ` is at distance at most
`max (|t₀ - y|, ρ) (1 + 2 δ / ρ)` from `c y`. -/
private theorem abs_sub_mul_le_max_mul {t t₀ y c ρ δ : ℝ} (hρ : 0 < ρ)
    (h : |t - t₀| + |y - c * y| ≤ 2 * δ) :
    |t - c * y| ≤ max |t₀ - y| ρ * (1 + 2 * δ / ρ) := by
  have hδ : 0 ≤ δ := by linarith [abs_nonneg (t - t₀), abs_nonneg (y - c * y)]
  have hw : ρ ≤ max |t₀ - y| ρ := le_max_right _ _
  have h1 : |t - c * y| ≤ |t - t₀| + |t₀ - y| + |y - c * y| := by
    linarith [abs_sub_le t t₀ (c * y), abs_sub_le t₀ y (c * y)]
  have h2 : 2 * δ ≤ max |t₀ - y| ρ * (2 * δ / ρ) := by
    rw [mul_div_assoc', le_div_iff₀ hρ]
    nlinarith [mul_le_mul_of_nonneg_right hw (by linarith : (0 : ℝ) ≤ 2 * δ)]
  linarith [le_max_left |t₀ - y| ρ]

/-- A dilated particle `c y` with `|c y| ≤ R`, for `0 < c ≤ 1` and `|R| (1 / c - 1) ≤ δ`, is
within `δ` of `y`, and `|y| ≤ |R| + δ`. -/
private theorem abs_sub_mul_le_and_abs_le {c y R δ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hcR : |R| * (1 / c - 1) ≤ δ) (hy : |c * y| ≤ R) : |y - c * y| ≤ δ ∧ |y| ≤ |R| + δ := by
  have h1 : c * |y| ≤ |R| := by
    have : |c * y| = c * |y| := by rw [abs_mul, abs_of_pos hc]
    linarith [le_abs_self R]
  have h2 : |y| ≤ |R| / c := by
    rw [le_div_iff₀ hc]
    linarith
  have h3 : |R| / c = |R| + |R| * (1 / c - 1) := by ring
  have h4 : |y - c * y| = (1 - c) * |y| := by
    rw [show y - c * y = (1 - c) * y by ring, abs_mul, abs_of_nonneg (by linarith)]
  refine ⟨?_, by linarith⟩
  rw [h4]
  have h5 : (1 - c) * |y| ≤ (1 - c) * (|R| / c) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : (1 - c) * (|R| / c) = |R| * (1 / c - 1) := by
    field_simp
  linarith

/-- On the good event, where the linear statistic of `φ = log (max (|t₀ - ·|, ρ))` is below `n a`,
the interaction of a particle `t` within `δ` of `t₀` with `n` dilated particles `c yⱼ` in
`[-R, R]` is at most `exp (β n (a + log (1 + 2 δ / ρ)))`. -/
private theorem prod_abs_sub_mul_rpow_le_of_sum_lt (hβ : 0 < β) {n : ℕ} {c t t₀ ρ δ R a : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hc1 : c ≤ 1) (hcR : |R| * (1 / c - 1) ≤ δ) (ht : |t - t₀| < δ)
    {φ : ℝ → ℝ} (hφ : ∀ y, |y| ≤ |R| + δ → φ y = log (max |t₀ - y| ρ)) {y : Fin n → ℝ}
    (hy : ∀ j, |c * y j| ≤ R) (hsum : ∑ j, φ (y j) < n * a) :
    ∏ j, |t - c * y j| ^ β ≤ exp (β * n * (a + log (1 + 2 * δ / ρ))) := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt ht
  have hfac (j : Fin n) : |t - c * y j| ^ β ≤ exp (β * (φ (y j) + log (1 + 2 * δ / ρ))) := by
    have hyj := abs_sub_mul_le_and_abs_le hc hc1 hcR (hy j)
    have hw : 0 < max |t₀ - y j| ρ := hρ.trans_le (le_max_right _ _)
    have hL : 0 < 1 + 2 * δ / ρ := by positivity
    rw [hφ _ hyj.2, ← log_mul hw.ne' hL.ne', mul_comm β, ← rpow_def_of_pos (mul_pos hw hL)]
    exact rpow_le_rpow (abs_nonneg _) (abs_sub_mul_le_max_mul hρ (by linarith [hyj.1, ht.le]))
      hβ.le
  calc ∏ j, |t - c * y j| ^ β ≤ ∏ j, exp (β * (φ (y j) + log (1 + 2 * δ / ρ))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hfac j
    _ = exp (β * ∑ j, φ (y j) + β * n * log (1 + 2 * δ / ρ)) := by
        rw [← exp_sum]
        congr 1
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ exp (β * n * (a + log (1 + 2 * δ / ρ))) := by
        refine exp_le_exp.2 ?_
        nlinarith [mul_lt_mul_of_pos_left hsum hβ]

/-- Everywhere, the interaction of a particle `t` within `δ` of `t₀` with `n` dilated particles in
`[-R, R]` is at most `(|t₀| + δ + |R|)^(β n)`. -/
private theorem prod_abs_sub_mul_rpow_le (hβ : 0 < β) {n : ℕ} {c t t₀ δ R : ℝ}
    (ht : |t - t₀| < δ) {y : Fin n → ℝ} (hy : ∀ j, |c * y j| ≤ R) :
    ∏ j, |t - c * y j| ^ β ≤ exp (β * n * log (|t₀| + δ + |R|)) := by
  have hB : 0 < |t₀| + δ + |R| := by linarith [abs_nonneg (t - t₀), abs_nonneg t₀, abs_nonneg R]
  calc ∏ j, |t - c * y j| ^ β ≤ ∏ _j : Fin n, (|t₀| + δ + |R|) ^ β := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
          rpow_le_rpow (abs_nonneg _) ?_ hβ.le
        obtain ⟨h1, h2⟩ := abs_le.1 (hy j)
        obtain ⟨h3, h4⟩ := abs_lt.1 ht
        rw [abs_le]
        constructor <;> linarith [neg_abs_le t₀, le_abs_self t₀, le_abs_self R]
    _ = exp (β * n * log (|t₀| + δ + |R|)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, rpow_def_of_pos hB,
          ← exp_natCast_mul]
        ring_nf

/-- The expected interaction of a particle `t` within `δ` of `t₀` with the `n` dilated particles of
the Gaussian gas lying in `[-R, R]`: at most `exp (β n (a + log (1 + 2 δ / ρ)))` on the good event,
plus `(|t₀| + δ + |R|)^(β n)` times the probability that the linear statistic of
`φ = log (max (|t₀ - ·|, ρ))` is at least `n a`. -/
private theorem setLIntegral_prod_abs_sub_mul_rpow_le (hβ : 0 < β) {n : ℕ} {c t t₀ ρ δ R a : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hc1 : c ≤ 1) (hcR : |R| * (1 / c - 1) ≤ δ) (ht : |t - t₀| < δ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : ∀ y, |y| ≤ |R| + δ → φ y = log (max |t₀ - y| ρ)) :
    ∫⁻ y in (c • ·) ⁻¹' {y : Fin n → ℝ | ∀ j, |y j| ≤ R},
        ENNReal.ofReal (∏ j, |t - c * y j| ^ β) ∂betaGasMeasure n β (fun s ↦ s ^ 2 / 2) ≤
      ENNReal.ofReal (exp (β * n * (a + log (1 + 2 * δ / ρ)))) *
          betaGasMeasure n β (fun s ↦ s ^ 2 / 2) univ +
        ENNReal.ofReal (exp (β * n * log (|t₀| + δ + |R|))) *
          betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | n * a ≤ ∑ j, φ (y j)} := by
  have hbad : MeasurableSet {y : Fin n → ℝ | n * a ≤ ∑ j, φ (y j)} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun j _ ↦ hφm.comp (measurable_pi_apply j))
  have hS : MeasurableSet {y : Fin n → ℝ | ∀ j, |y j| ≤ R} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (by fun_prop) measurable_const
  calc _ ≤ ∫⁻ y in (c • ·) ⁻¹' {y : Fin n → ℝ | ∀ j, |y j| ≤ R},
        (ENNReal.ofReal (exp (β * n * (a + log (1 + 2 * δ / ρ)))) +
          {y : Fin n → ℝ | n * a ≤ ∑ j, φ (y j)}.indicator
            (fun _ ↦ ENNReal.ofReal (exp (β * n * log (|t₀| + δ + |R|)))) y)
          ∂betaGasMeasure n β (fun s ↦ s ^ 2 / 2) := by
        refine setLIntegral_mono' (measurable_const_smul c hS) fun y hy ↦ ?_
        simp only [mem_preimage, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hy
        by_cases hb : n * a ≤ ∑ j, φ (y j)
        · rw [indicator_of_mem (show y ∈ {y : Fin n → ℝ | n * a ≤ ∑ j, φ (y j)} from hb)]
          exact le_add_left (ENNReal.ofReal_le_ofReal (prod_abs_sub_mul_rpow_le hβ ht hy))
        · rw [indicator_of_notMem (show y ∉ {y : Fin n → ℝ | n * a ≤ ∑ j, φ (y j)} from hb),
            add_zero]
          exact ENNReal.ofReal_le_ofReal (prod_abs_sub_mul_rpow_le_of_sum_lt hβ hρ hc hc1 hcR ht hφ
            hy (not_le.1 hb))
    _ ≤ _ := setLIntegral_le_lintegral _ _
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hbad]

/-- If moreover the linear statistic of `φ` is at least `n a` with probability at most
`exp (-κ n²)`, and `β (log (|t₀| + δ + |R|) - a - log (1 + 2 δ / ρ)) ≤ κ n`, the expected
interaction is at most twice the bound `exp (β n (a + log (1 + 2 δ / ρ)))` of the good event. -/
private theorem setLIntegral_prod_abs_sub_mul_rpow_le_two_mul (hβ : 0 < β) {n : ℕ}
    {c t t₀ ρ δ R a κ : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hc1 : c ≤ 1) (hcR : |R| * (1 / c - 1) ≤ δ)
    (ht : |t - t₀| < δ) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : ∀ y, |y| ≤ |R| + δ → φ y = log (max |t₀ - y| ρ))
    (hbad : betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | n * a ≤ ∑ j, φ (y j)} ≤
      ENNReal.ofReal (exp (-κ * (n : ℝ) ^ 2)))
    (hnκ : β * (log (|t₀| + δ + |R|) - a - log (1 + 2 * δ / ρ)) ≤ κ * n) :
    ∫⁻ y in (c • ·) ⁻¹' {y : Fin n → ℝ | ∀ j, |y j| ≤ R},
        ENNReal.ofReal (∏ j, |t - c * y j| ^ β) ∂betaGasMeasure n β (fun s ↦ s ^ 2 / 2) ≤
      2 * ENNReal.ofReal (exp (β * n * (a + log (1 + 2 * δ / ρ)))) := by
  have : IsProbabilityMeasure (betaGasMeasure n β fun s ↦ s ^ 2 / 2) :=
    isProbabilityMeasure_betaGasMeasure n β _ (integrable_betaGasWeight_quadratic n hβ)
  -- The bad event costs at most the good bound.
  have hG : ENNReal.ofReal (exp (β * n * log (|t₀| + δ + |R|))) *
      ENNReal.ofReal (exp (-κ * n ^ 2)) ≤
        ENNReal.ofReal (exp (β * n * (a + log (1 + 2 * δ / ρ)))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    nlinarith [mul_le_mul_of_nonneg_left hnκ (Nat.cast_nonneg (α := ℝ) n)]
  refine (setLIntegral_prod_abs_sub_mul_rpow_le hβ hρ hc hc1 hcR ht (a := a) hφm hφ).trans ?_
  rw [measure_univ, mul_one]
  exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hbad bot_le).trans hG)).trans_eq
    (two_mul _).symm

/-- The exponent of the upper bound for one particle near `t₀`: with the window `δ` and the
truncation chosen as in `exists_eventually_betaGasMeasure_sq_div_two_setOf_zero_mem_ball_le`,
`2 δ exp (-(β N / 4) (t₀² - δ (2 |t₀| + δ))) · 2 exp (β n (a + L))` is at most
`exp (N (β I - (β / 4) t₀² + η))` for `N = n + 1`. -/
private theorem exp_mul_two_mul_exp_mul_le {n : ℕ} {β η δ t₀ a L I : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) (hL : β * L < η / 8) (hδt : β * (δ * (2 * |t₀| + δ)) / 4 < η / 8)
    (hβa : β * a < β * I + η / 4) (hn : log (4 * δ) + β * |a + L| ≤ (n + 1) * (η / 2)) :
    exp (-(β * (n + 1) / 4) * (t₀ ^ 2 - δ * (2 * |t₀| + δ))) * (2 * exp (β * n * (a + L))) *
        (2 * δ) ≤ exp ((n + 1) * (β * I - β / 4 * t₀ ^ 2 + η)) := by
  rw [show exp (-(β * (n + 1) / 4) * (t₀ ^ 2 - δ * (2 * |t₀| + δ))) *
      (2 * exp (β * n * (a + L))) * (2 * δ) = exp (log (4 * δ) +
        (-(β * (n + 1) / 4) * (t₀ ^ 2 - δ * (2 * |t₀| + δ)) + β * n * (a + L))) by
    rw [exp_add, exp_add, exp_log (by linarith)]
    ring]
  refine exp_le_exp.2 ?_
  have hn1 : (0 : ℝ) ≤ n + 1 := by positivity
  nlinarith [hn, mul_le_mul_of_nonneg_left hδt.le hn1, mul_le_mul_of_nonneg_left hL.le hn1,
    mul_le_mul_of_nonneg_left hβa.le hn1, mul_le_mul_of_nonneg_left (neg_le_abs (a + L)) hβ.le]

/-- The truncated potential and its concentration. For `t₀`, `R` and `η > 0` there are `ρ > 0`, a
measurable `φ` equal to `log (max (|t₀ - ·|, ρ))` on `[-(|R| + 1), |R| + 1]`, and
`a < ∫ log |t₀ - u| dσ(u) + η` such that the linear statistic of `φ` over the `n` particles of the
Gaussian gas is at least `n a` with probability eventually at most `exp (-κ n²)`. -/
private theorem exists_log_max_abs_sub_concentration (hβ : 0 < β) (t₀ R : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ y, |y| ≤ |R| + 1 → φ y = log (max |t₀ - y| ρ)) ∧
      ∃ a < (∫ u, log |t₀ - u| ∂semicircleReal 0 1) + η, ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
        betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | n * a ≤ ∑ j, φ (y j)} ≤
          ENNReal.ofReal (exp (-κ * (n : ℝ) ^ 2)) := by
  set I := ∫ u, log |t₀ - u| ∂semicircleReal 0 1
  let _ := nullSingletonClass_semicircleReal 0 (v := 1) one_pos
  obtain ⟨ρ, hρI, hρ⟩ := (((tendsto_order.1 (Measure.tendsto_integral_log_max_abs_sub _ t₀
    ((semicircleReal 0 1).ae_ne t₀) (integrable_log_abs_sub_semicircleReal t₀ 0 1))).2
      (I + η / 2) (by linarith)).and (Ioc_mem_nhdsGT one_pos)).exists
  set K := |t₀| + |R| + 3
  have hρK : ρ ≤ K := hρ.2.trans (by linarith [abs_nonneg t₀, abs_nonneg R])
  have hpos (y : ℝ) : 0 < min (max |t₀ - y| ρ) K :=
    lt_min (hρ.1.trans_le (le_max_right _ _)) (hρ.1.trans_le hρK)
  set φ : ℝ → ℝ := fun y ↦ log (min (max |t₀ - y| ρ) K)
  have hφc : Continuous φ := (((continuous_const.sub continuous_id).abs.max continuous_const).min
    continuous_const).log fun y ↦ (hpos y).ne'
  have hφ (y : ℝ) (hy : |y| ≤ |R| + 2) : φ y = log (max |t₀ - y| ρ) := by
    have : max |t₀ - y| ρ ≤ K := max_le (by linarith [abs_sub t₀ y]) hρK
    simp only [φ, min_eq_left this]
  have hφb (y : ℝ) : ‖-φ y‖ ≤ |log ρ| + |log K| := by
    have h1 : log ρ ≤ φ y := log_le_log hρ.1 (le_min (le_max_right _ _) hρK)
    have h2 : φ y ≤ log K := log_le_log (hpos y) (min_le_right _ _)
    rw [norm_neg, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (log ρ), le_abs_self (log K), abs_nonneg (log ρ),
      abs_nonneg (log K)]
  have hφσ : ∫ y, φ y ∂semicircleReal 0 1 = ∫ y, log (max |t₀ - y| ρ) ∂semicircleReal 0 1 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with y hy
    simp only [NNReal.coe_one, sqrt_one, mul_one, zero_sub, zero_add, mem_Icc] at hy
    exact hφ y (by rw [abs_le]; constructor <;> linarith [abs_nonneg R])
  obtain ⟨κ, hκ, hconc⟩ := exists_eventually_betaGasMeasure_sq_div_two_setOf_sum_le_le hβ
    (φ := fun y ↦ -φ y) hφc.neg hφb (a := -(∫ y, φ y ∂semicircleReal 0 1 + η / 4))
    (by rw [integral_neg]; linarith)
  refine ⟨ρ, hρ.1, φ, hφc.measurable, fun y hy ↦ hφ y (by linarith),
    ∫ y, φ y ∂semicircleReal 0 1 + η / 4, by rw [hφσ]; linarith, κ, hκ,
    hconc.mono fun n hn ↦ (measure_mono fun y hy ↦ ?_).trans hn⟩
  simp only [mem_ofPred_eq, Finset.sum_neg_distrib] at hy ⊢
  linarith

/-- For `|t - t₀| < δ`, `t² ≥ t₀² - δ (2 |t₀| + δ)`. -/
private theorem sq_sub_mul_le_sq {t t₀ δ : ℝ} (ht : |t - t₀| < δ) :
    t₀ ^ 2 - δ * (2 * |t₀| + δ) ≤ t ^ 2 := by
  have h1 : |t₀| - |t| ≤ |t - t₀| := by rw [abs_sub_comm t]; exact abs_sub_abs_le_abs_sub t₀ t
  rw [← sq_abs t, ← sq_abs t₀]
  rcases le_total δ |t₀| with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |t| - (|t₀| - δ))
      (by linarith [abs_nonneg t] : (0 : ℝ) ≤ |t| + (|t₀| - δ)), sq_nonneg δ]
  · nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg t₀), sq_nonneg |t|, abs_nonneg t₀]

/-- A choice of the window `δ`: for `ρ > 0` and `η > 0` there is `δ ∈ (0, 1]` with
`β log (1 + 2 δ / ρ) < η` and `β δ (2 |t₀| + δ) / 4 < η`. -/
private theorem exists_window (β t₀ : ℝ) {ρ η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, β * log (1 + 2 * δ / ρ) < η ∧ β * (δ * (2 * |t₀| + δ)) / 4 < η ∧ δ ∈ Ioc 0 1 := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), β * log (1 + 2 * δ / ρ) < η := by
    have hc : ContinuousAt (fun δ : ℝ ↦ β * log (1 + 2 * δ / ρ)) 0 :=
      continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by simp))
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using hη)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), β * (δ * (2 * |t₀| + δ)) / 4 < η := by
    have hc : ContinuousAt (fun δ : ℝ ↦ β * (δ * (2 * |t₀| + δ)) / 4) 0 := by fun_prop
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using hη)
  exact (h1.and (h2.and (Ioc_mem_nhdsGT one_pos))).exists.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2⟩

/-- The dilation `c = √(n / (n + 1))` of the `n`-particle gas tends to `1`, so eventually
`0 < c ≤ 1` and `|R| (1 / c - 1) ≤ δ` for every `δ > 0`. -/
private theorem eventually_dilation (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 0 < √(n / (n + 1) : ℝ) ∧ √(n / (n + 1) : ℝ) ≤ 1 ∧
      |R| * (1 / √(n / (n + 1) : ℝ) - 1) ≤ δ := by
  have hc := (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
  rw [sqrt_one] at hc
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).div hc one_ne_zero).sub_const 1).const_mul |R|
  rw [div_one, sub_self, mul_zero] at h
  filter_upwards [(tendsto_order.1 h).2 δ hδ, eventually_ge_atTop 1] with n hn hn1
  refine ⟨sqrt_pos.2 (by positivity), sqrt_le_one.2 (div_le_one_of_le₀ (by linarith)
    (by positivity)), hn.le⟩

/-- **The upper bound for one particle near `t₀`** (Anderson, Guionnet and Zeitouni, proof of
Theorem 2.6.6). Let `β > 0`. For every `t₀`, `R` and `η > 0` there is `δ > 0` such that, eventually
in `n`, the first of `N = n + 1` particles of the Gaussian beta gas lies within `δ` of `t₀` while
the others lie in `[-R, R]` with probability at most
`(Z' / Z) exp (N (β ∫ log |t₀ - u| dσ(u) - (β / 4) t₀² + η))`, where `Z` is the partition function
of the `N`-particle gas, `Z'` that of the `n`-particle gas with potential `((n + 1) / n) s² / 2`,
and `σ` the standard semicircle law. -/
theorem exists_eventually_betaGasMeasure_sq_div_two_setOf_zero_mem_ball_le (hβ : 0 < β)
    (t₀ R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
          {z | z 0 ∈ Metric.ball t₀ δ ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, |y j| ≤ R}} ≤
        ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
          betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) *
            exp ((n + 1) *
              (β * (∫ u, log |t₀ - u| ∂semicircleReal 0 1) - β / 4 * t₀ ^ 2 + η))) := by
  set I := ∫ u, log |t₀ - u| ∂semicircleReal 0 1
  obtain ⟨ρ, hρ, φ, hφm, hφ, a, ha, κ, hκ, hconc⟩ :=
    exists_log_max_abs_sub_concentration hβ t₀ R (η := η / (4 * β)) (by positivity)
  obtain ⟨δ, hL, hδt, hδ⟩ := exists_window β t₀ (ρ := ρ) (η := η / 8) (by positivity)
  refine ⟨δ, hδ.1, ?_⟩
  set L := log (1 + 2 * δ / ρ)
  have hβa : β * a < β * I + η / 4 := by
    have h4 : β * (η / (4 * β)) = η / 4 := by
      field_simp
    have := mul_lt_mul_of_pos_left ha hβ
    rw [mul_add, h4] at this
    exact this
  have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (η / 2)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
  refine (hconc.and ((eventually_dilation R hδ.1).and ((hlin.eventually_ge_atTop (log (4 * δ) +
    β * |a + L|)).and ((tendsto_natCast_atTop_atTop.const_mul_atTop hκ).eventually_ge_atTop
      (β * (log (|t₀| + δ + |R|) - a - L)))))).mono fun n ⟨hbad, ⟨hc, hc1, hcR⟩, hn, hnκ⟩ ↦ ?_
  set q := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
    betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)
  have hq : 0 ≤ q := div_nonneg (betaGasPartitionFunction_nonneg _ _ _)
    (betaGasPartitionFunction_nonneg _ _ _)
  have hS : MeasurableSet {y : Fin n → ℝ | ∀ j, |y j| ≤ R} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (by fun_prop) measurable_const
  rw [betaGasMeasure_sq_div_two_setOf_zero_mem_tail_mem hβ Metric.isOpen_ball.measurableSet hS]
  calc _ ≤ ∫⁻ _ in Metric.ball t₀ δ,
        ENNReal.ofReal (q * exp (-(β * (n + 1) / 4) * (t₀ ^ 2 - δ * (2 * |t₀| + δ)))) *
          (2 * ENNReal.ofReal (exp (β * n * (a + L)))) := by
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun t ht ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq] at ht
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hq))
          (setLIntegral_prod_abs_sub_mul_rpow_le_two_mul hβ hρ hc hc1 hcR ht hφm
            (fun y hy ↦ hφ y (by linarith [hδ.2])) hbad hnκ)
        refine exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left (sq_sub_mul_le_sq ht)
          (by positivity : (0 : ℝ) ≤ β * (n + 1))]
    _ ≤ _ := by
        rw [setLIntegral_const, Real.volume_ball, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
          simpa only [mul_assoc] using exp_mul_two_mul_exp_mul_le hβ hδ.1 hL hδt hβa hn) hq)

/-! ### The ratio of partition functions -/

/-- By the symmetry `x ↦ -x` of the Gaussian beta gas, some particle lies below `-M` exactly as
likely as some particle lies above `M`. -/
private theorem betaGasMeasure_sq_div_two_setOf_exists_lt_neg (n : ℕ) (β M : ℝ) :
    betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | ∃ j, y j < -M} =
      betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | ∃ j, M < y j} := by
  have hm : MeasurableSet {y : Fin n → ℝ | ∃ j, M < y j} := by measurability
  conv_rhs => rw [← map_neg_betaGasMeasure n β (V := fun s ↦ s ^ 2 / 2) fun s ↦ by ring]
  rw [Measure.map_apply measurable_neg hm]
  congr 1
  ext y
  simp only [mem_ofPred_eq, mem_preimage, Pi.neg_apply, lt_neg]

/-- Under the edge input, all `N = n + 1` particles of the Gaussian gas lie in `[-3, 3]` with
probability at least `1 / 2` for large `n`: by symmetry, some particle lies below `-3` exactly as
likely as some particle lies above `3`. -/
private theorem eventually_one_half_le_betaGasMeasure_sq_div_two_setOf_forall_abs_le (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ≥0∞) ≤
      betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2) {z | ∀ j, |z j| ≤ 3} := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (hedge 3 (by norm_num))
  have h2 := h.add h
  rw [add_zero] at h2
  filter_upwards [(tendsto_order.1 h2).2 (1 / 2) (by norm_num)] with n hn
  set P := betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_betaGasMeasure (n + 1) β _ (integrable_betaGasWeight_quadratic (n + 1) hβ)
  have hsub : {z : Fin (n + 1) → ℝ | ∀ j, |z j| ≤ 3}ᶜ ⊆
      {z | ∃ j, 3 < z j} ∪ {z | ∃ j, z j < -3} := by
    intro z hz
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hz
    obtain ⟨j, hj⟩ := hz
    rcases lt_abs.1 hj with h | h
    · exact Or.inl ⟨j, h⟩
    · exact Or.inr ⟨j, by linarith⟩
  have hm : MeasurableSet {z : Fin (n + 1) → ℝ | ∀ j, |z j| ≤ 3} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (by fun_prop) measurable_const
  have hc : P {z : Fin (n + 1) → ℝ | ∀ j, |z j| ≤ 3}ᶜ ≤ 1 / 2 := by
    refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
    rw [betaGasMeasure_sq_div_two_setOf_exists_lt_neg]
    exact hn.le
  rw [← compl_compl {z : Fin (n + 1) → ℝ | ∀ j, |z j| ≤ 3}, prob_compl_eq_one_sub hm.compl]
  calc (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
    _ ≤ 1 - P {z : Fin (n + 1) → ℝ | ∀ j, |z j| ≤ 3}ᶜ := tsub_le_tsub_left hc 1

/-- The arithmetic of the lower half of the ratio of partition functions: if
`1 / 2 ≤ m q exp (N (-β / 2 + η / 2))` and `N⁻¹ log (2 m) < η / 2` for `N = n + 1`, then
`β / 2 - η ≤ N⁻¹ log q`. -/
private theorem le_log_div_of_one_half_le_mul {n : ℕ} {β η q m : ℝ} (hq : 0 < q)
    (h : 1 / 2 ≤ m * (q * exp ((n + 1) * (-(β / 2) + η / 2))))
    (hlog : log (2 * m) / (n + 1) < η / 2) :
    β / 2 - η ≤ log q / (n + 1) := by
  have hm : 0 < m := by
    by_contra hm
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hm)
      (mul_pos hq (exp_pos ((n + 1) * (-(β / 2) + η / 2)))).le]
  have hl := log_le_log (by norm_num) h
  rw [log_mul hm.ne' (by positivity), log_mul hq.ne' (exp_pos _).ne', log_exp, one_div,
    log_inv] at hl
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  rw [div_lt_iff₀ hn1, log_mul two_ne_zero hm.ne'] at hlog
  rw [le_div_iff₀ hn1]
  nlinarith

/-- **The ratio of partition functions is at least `β / 2 - o(1)`** (Anderson, Guionnet and
Zeitouni, Lemma 2.6.7, lower half). Let `β > 0`, and assume that the largest particle of the
`n`-particle Gaussian beta gas exceeds any `M > 2` with probability tending to `0`. Then for every
`η > 0`, eventually `N⁻¹ log (Z'ₙ / Z_N) ≥ β / 2 - η`, where `Z_N` is the partition function of
the `N = n + 1`-particle Gaussian gas and `Z'ₙ` that of the `n`-particle gas with potential
`((n + 1) / n) s² / 2`. All particles lie in `[-3, 3]` with probability at least `1 / 2`; covering
`[-3, 3]` by finitely many windows of the upper bound for one particle, and using
`β ∫ log |t - u| dσ(u) - (β / 4) t² ≤ -β / 2`, this probability is at most a constant times
`(Z'ₙ / Z_N) exp (N (-β / 2 + η / 2))`. -/
theorem eventually_le_log_betaGasPartitionFunction_div (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, β / 2 - η ≤
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1) := by
  choose δ hδ hev using fun t : ℝ ↦
    exists_eventually_betaGasMeasure_sq_div_two_setOf_zero_mem_ball_le hβ t 3 (half_pos hη)
  obtain ⟨T, -, hT⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).elim_nhds_subcover
    (fun t ↦ Metric.ball t (δ t)) fun t _ ↦ Metric.ball_mem_nhds t (hδ t)
  have hlog : Tendsto (fun n : ℕ ↦ log (2 * T.card) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine ((eventually_one_half_le_betaGasMeasure_sq_div_two_setOf_forall_abs_le hβ hedge).and
    (((eventually_all_finset T).2 fun t _ ↦ hev t).and
      ((tendsto_order.1 hlog).2 (η / 2) (half_pos hη)))).mono fun n ⟨hn, hnT, hlogn⟩ ↦ ?_
  set q := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
    betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)
  have hq : 0 < q := div_pos (betaGasPartitionFunction_const_mul_sq_div_two_pos n hβ)
    (betaGasPartitionFunction_pos_of_integrable (n + 1) β _
      (integrable_betaGasWeight_quadratic (n + 1) hβ))
  have hbound : (1 / 2 : ℝ≥0∞) ≤
      T.card * ENNReal.ofReal (q * exp ((n + 1) * (-(β / 2) + η / 2))) := by
    refine hn.trans ?_
    calc _ ≤ betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2) (⋃ t ∈ T,
          {z | z 0 ∈ Metric.ball t (δ t) ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, |y j| ≤ 3}}) := by
          refine measure_mono fun z hz ↦ ?_
          obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (hT (abs_le.1 (hz 0)))
          exact mem_iUnion₂.2 ⟨t, ht, hzt, fun j ↦ hz j.succ⟩
      _ ≤ ∑ t ∈ T, betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
          {z | z 0 ∈ Metric.ball t (δ t) ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, |y j| ≤ 3}} :=
          measure_biUnion_finset_le T _
      _ ≤ ∑ _t ∈ T, ENNReal.ofReal (q * exp ((n + 1) * (-(β / 2) + η / 2))) := by
          refine Finset.sum_le_sum fun t ht ↦ (hnT t ht).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hq.le))
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (integral_log_abs_sub_semicircleReal_zero_one_le t)
            hβ.le]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine le_log_div_of_one_half_le_mul hq ?_ hlogn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbound
  exact hbound

/-- **The ratio of partition functions** (Anderson, Guionnet and Zeitouni, Lemma 2.6.7). Let
`β > 0`, and assume that the largest particle of the `n`-particle Gaussian beta gas exceeds any
`M > 2` with probability tending to `0`. Then `N⁻¹ log (Z'ₙ / Z_N) → β / 2`, where `Z_N` is the
partition function of the `N = n + 1`-particle Gaussian gas and `Z'ₙ` that of the `n`-particle gas
with potential `((n + 1) / n) s² / 2`. No closed form of the partition functions is used: the two
halves come from the two bounds for one particle above, and near, the bulk. -/
theorem tendsto_log_betaGasPartitionFunction_sq_div_two_div (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1)) atTop (𝓝 (β / 2)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_le_log_betaGasPartitionFunction_div hβ hedge
      (η := (β / 2 - a) / 2) (by linarith)] with n hn
    linarith
  · filter_upwards [eventually_log_betaGasPartitionFunction_div_le hβ hedge
      (η := (b - β / 2) / 2) (by linarith)] with n hn
    linarith

/-! ### The local upper bound -/

/-- The largest particle lies within `min δ 1` of `x` only if some particle lies within `δ` of `x`
while all particles lie in `[-R, R]`, for `R ≥ max M (x + 1)`, or some particle lies below `-M`. -/
private theorem preimage_iSup_ball_subset {n : ℕ} {x δ M R : ℝ} (hMR : M ≤ R) (hxR : x + 1 ≤ R) :
    (fun y : Fin (n + 1) → ℝ ↦ ⨆ i, y i) ⁻¹' Metric.ball x (min δ 1) ⊆
      {z | (∃ i, z i ∈ Metric.ball x δ) ∧ z ∈ {z : Fin (n + 1) → ℝ | ∀ j, |z j| ≤ R}} ∪
        {z | ∃ j, z j < -M} := by
  intro z hz
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := z)
  by_cases hlow : ∃ j, z j < -M
  · exact Or.inr hlow
  simp only [not_exists, not_lt] at hlow
  refine Or.inl ⟨⟨i, ?_⟩, fun j ↦ ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, hi]
    exact hz.trans_le (min_le_left _ _)
  · have hzj : z j ≤ ⨆ i, z i := le_ciSup (finite_range z).bddAbove j
    have := (abs_lt.1 hz).2
    rw [abs_le]
    constructor <;> linarith [min_le_right δ 1, hlow j]

/-- The splitting of the event that the largest particle lies within `min δ 1` of `x`, for an
upper bound `M` of a set `C`: by exchangeability some particle within `δ` of `x` with all
particles in `[-R, R]`, `R = max M (x + 1)`, costs at most `N` times the event for the first
particle, and by symmetry a particle below `-M` is as likely as one above `M`, which forces the
largest particle out of `C`. -/
private theorem map_iSup_ball_le {n : ℕ} {x δ M : ℝ} {C : Set ℝ} (hM : M ∈ upperBounds C) :
    (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i)
        (Metric.ball x (min δ 1)) ≤
      ((n : ℝ≥0∞) + 1) * betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
        {z | z 0 ∈ Metric.ball x δ ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, |y j| ≤ max M (x + 1)}} +
      (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i) Cᶜ := by
  rw [Measure.map_apply (.iSup measurable_pi_apply) Metric.isOpen_ball.measurableSet]
  refine (measure_mono (preimage_iSup_ball_subset (le_max_left M (x + 1))
    (le_max_right M (x + 1)))).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (betaGasMeasure_setOf_exists_mem_and_mem_le (n + 1) β _ _
      (S := {z : Fin (n + 1) → ℝ | ∀ j, |z j| ≤ max M (x + 1)}) (fun σ z hz j ↦ hz (σ j))
        0).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (measure_mono fun z hz ↦ ⟨hz.1, fun j ↦ hz.2 j.succ⟩) bot_le
  · rw [betaGasMeasure_sq_div_two_setOf_exists_lt_neg]
    refine (measure_mono fun z hz ↦ ?_).trans
      (Measure.le_map_apply (Measurable.iSup measurable_pi_apply).aemeasurable _)
    obtain ⟨k, hk⟩ := hz
    exact fun hzC ↦ (hk.trans_le (le_ciSup (finite_range z).bddAbove k)).not_ge (hM hzC)

/-- The upper rate of `N` times the probability that the first particle lies within `δ` of `x`
while the others lie in `[-R, R]`: under the edge input, the eventual bound
`(Z' / Z) exp (N (β I - (β / 4) x² + η))` with `I = ∫ log |x - u| dσ(u)` gives the upper rate
`β / 2 + β I - (β / 4) x² + η`, since `N⁻¹ log N → 0` and `N⁻¹ log (Z' / Z) → β / 2`. -/
private theorem limsup_log_natCast_add_one_mul_betaGasMeasure_le (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    {x δ R η : ℝ} (hev : ∀ᶠ n : ℕ in atTop,
      betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
          {z | z 0 ∈ Metric.ball x δ ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, |y j| ≤ R}} ≤
        ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
          betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) *
            exp ((n + 1) * (β * (∫ u, log |x - u| ∂semicircleReal 0 1) - β / 4 * x ^ 2 + η)))) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
      (((n : ℝ≥0∞) + 1) * betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
        {z | z 0 ∈ Metric.ball x δ ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, |y j| ≤ R}})) atTop ≤
      ((β / 2 + (β * (∫ u, log |x - u| ∂semicircleReal 0 1) - β / 4 * x ^ 2 + η) : ℝ) : EReal) := by
  set I := ∫ u, log |x - u| ∂semicircleReal 0 1
  set s : ℕ → ℝ := fun n ↦ log ((n : ℝ) + 1) / (n + 1) +
    log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
      betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1) +
        (β * I - β / 4 * x ^ 2 + η) with hs_def
  have hs : Tendsto s atTop (𝓝 (β / 2 + (β * I - β / 4 * x ^ 2 + η))) := by
    have h1 : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 1) / (n + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using this
    simpa using (h1.add (tendsto_log_betaGasPartitionFunction_sq_div_two_div hβ hedge)).add_const
      (β * I - β / 4 * x ^ 2 + η)
  refine TauCeti.ENNReal.limsup_coe_mul_log_le_of_le_ofReal_exp_div
    (.of_forall fun n ↦ by positivity) (hev.mono fun n hn ↦ ?_) hs
  have hq : 0 < betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
      betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) :=
    div_pos (betaGasPartitionFunction_const_mul_sq_div_two_pos n hβ)
      (betaGasPartitionFunction_pos_of_integrable (n + 1) β _
        (integrable_betaGasWeight_quadratic (n + 1) hβ))
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hexp : exp (s n / (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = ((n : ℝ) + 1) *
      (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) *
          exp ((n + 1) * (β * I - β / 4 * x ^ 2 + η))) := by
    rw [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, div_inv_eq_mul]
    have : s n * (n + 1) = log ((n : ℝ) + 1) + log
        (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
          betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) +
            (n + 1) * (β * I - β / 4 * x ^ 2 + η) := by
      simp only [hs_def]
      field_simp
    rw [this, exp_add, exp_add, exp_log hn1, exp_log hq]
    ring
  rw [hexp, ENNReal.ofReal_mul hn1.le, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  exact mul_le_mul_of_nonneg_left hn bot_le

/-- The local upper bound above the edge, up to `η`. -/
private theorem exists_limsup_log_map_iSup_betaGasMeasure_sq_div_two_le (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    (ht : IsExponentiallyTight atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map fun y ↦ ⨆ i, y i))
    {x : ℝ} (hx : 2 < x) {η : ℝ} (hη : 0 < η) :
    ∃ U ∈ 𝓝 x, limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i) U))
        atTop ≤ ((-(gaussianLargestEigenvalueRate β x).toReal + η : ℝ) : EReal) := by
  have hj := toReal_gaussianLargestEigenvalueRate_eq_integral_log hβ.le hx.le
  -- The largest particle leaves a compact set `C ⊆ (-∞, M]` at rate below `-J_β(x)`.
  obtain ⟨C, hC, hCt⟩ := isExponentiallyTight_iff.1 ht (gaussianLargestEigenvalueRate β x).toReal
  obtain ⟨M, hM⟩ := hC.bddAbove
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_betaGasMeasure_sq_div_two_setOf_zero_mem_ball_le hβ x
    (max M (x + 1)) (half_pos hη)
  refine ⟨Metric.ball x (min δ 1), Metric.ball_mem_nhds x (lt_min hδ one_pos), ?_⟩
  have hε : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  -- By the principle of the largest term, the rate is the larger of the two rates.
  calc _ ≤ limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        (((n : ℝ≥0∞) + 1) * betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
          {z | z 0 ∈ Metric.ball x δ ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, |y j| ≤ max M (x + 1)}} +
        (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i) Cᶜ)) atTop :=
        TauCeti.ENNReal.limsup_coe_mul_log_mono (.of_forall fun n ↦ map_iSup_ball_le hM)
    _ = max _ _ := TauCeti.ENNReal.limsup_coe_mul_log_add _ _ hε
    _ ≤ _ := by
        refine max_le ((limsup_log_natCast_add_one_mul_betaGasMeasure_le hβ hedge hev).trans
          (EReal.coe_le_coe_iff.2 (by linarith))) (hCt.trans ?_)
        rw [← EReal.coe_neg]
        exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **The local upper bound of the large deviations of the largest particle** (Anderson, Guionnet
and Zeitouni, Theorem 2.6.6, upper bound). Let `β > 0`, and assume that the largest particle of the
`n`-particle Gaussian beta gas exceeds any `M > 2` with probability tending to `0`, and that the
laws of the largest of `N = n + 1` particles are exponentially tight at speed `N`. Then at every
`x`, the infimum over the neighbourhoods `U` of `x` of the upper rates
`limsup N⁻¹ log P(max_i xᵢ ∈ U)` is at most `-J_β(x)`, where
`J_β = TauCeti.Probability.gaussianLargestEigenvalueRate β`. This is the upper-bound hypothesis
`hupper` of `TauCeti.Probability.hasWeakLDP_of_forall_nhds`. -/
theorem iInf_limsup_log_map_iSup_betaGasMeasure_sq_div_two_le (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    (ht : IsExponentiallyTight atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map fun y ↦ ⨆ i, y i)) (x : ℝ) :
    ⨅ U ∈ 𝓝 x, limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i) U))
        atTop ≤ -(gaussianLargestEigenvalueRate β x : EReal) := by
  rcases lt_trichotomy x 2 with hx | rfl | hx
  · -- Below the edge the largest particle lies in `(-∞, (x + 2) / 2]` at rate `-∞`.
    rw [gaussianLargestEigenvalueRate_of_lt hx, EReal.coe_ennreal_top, EReal.neg_top]
    refine (iInf₂_le (Iic ((x + 2) / 2)) (Iic_mem_nhds (by linarith))).trans_eq ?_
    exact (tendsto_log_map_iSup_betaGasMeasure_Iic (by fun_prop)
      tendsto_logarithmicConfinement_sq_div_two (integrable_exp_neg_mul_sq_div_two hβ)
      fun μ hμ ↦ pos_apply_Ioi_of_isMinOn_logarithmicEnergy_sq_div_two (by linarith) μ hμ).limsup_eq
  · -- At the edge the rate is `0`, and probabilities are at most `1`.
    rw [gaussianLargestEigenvalueRate_two, EReal.coe_ennreal_zero, neg_zero]
    refine (iInf₂_le univ univ_mem).trans (limsup_le_of_le (by isBoundedDefault)
      (.of_forall fun n ↦ ?_))
    have : IsProbabilityMeasure (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2) :=
      isProbabilityMeasure_betaGasMeasure (n + 1) β _
        (integrable_betaGasWeight_quadratic (n + 1) hβ)
    refine (TauCeti.ENNReal.coe_mul_log_monotone _ ((Measure.map_apply
      (Measurable.iSup measurable_pi_apply) MeasurableSet.univ).trans_le prob_le_one)).trans_eq ?_
    simp
  · have hJ : (gaussianLargestEigenvalueRate β x : EReal) =
        ((gaussianLargestEigenvalueRate β x).toReal : EReal) :=
      (EReal.coe_ennreal_toReal (by simp [hx.not_gt])).symm
    rw [hJ, ← EReal.coe_neg]
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    obtain ⟨U, hU, hlim⟩ := exists_limsup_log_map_iSup_betaGasMeasure_sq_div_two_le hβ hedge ht hx
      (η := z + (gaussianLargestEigenvalueRate β x).toReal) (by
        have := EReal.coe_lt_coe_iff.1 hz
        linarith)
    refine (iInf₂_le U hU).trans (hlim.trans_eq ?_)
    congr 1
    ring

end TauCeti.Probability
