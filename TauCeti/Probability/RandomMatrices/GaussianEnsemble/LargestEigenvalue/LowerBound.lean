/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.Principle
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Rate
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Probability.Distributions.BetaGas.OneParticle
import TauCeti.Probability.Distributions.BetaGas.Semicircle
import TauCeti.Probability.Distributions.Semicircle.LogPotential
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.EdgeLimit
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargeDeviation

/-!
# The lower bound of the largest-eigenvalue large deviations of the Gaussian beta gas

For the Gaussian beta gas of `N` particles, with weight
`exp (-(β N / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ|^β`, the largest particle satisfies a large deviation
principle at speed `N` with rate `J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt` for `x ≥ 2` and `+∞` below
`2` (Anderson–Guionnet–Zeitouni, Theorem 2.6.6). This file proves the lower bound of that
principle in its local form: for every `x` and every neighbourhood `U` of `x`,
`liminf N⁻¹ log P(max_i xᵢ ∈ U) ≥ -J_β(x)`. This is the hypothesis `hlower` of
`TauCeti.Probability.hasWeakLDP_of_forall_nhds`.

The proof is that of Anderson, Guionnet and Zeitouni. Split one particle `t` off the gas of
`N = n + 1` particles (`TauCeti.Probability.betaGasMeasure_sq_div_two_setOf_zero_mem_tail_mem`).
Let `t` lie in `(x, x + δ)` while the other `n` particles, after the dilation by
`√(n / (n + 1))`, all lie below some `M` with `2 < M < x`. Then `t` is the largest particle, and
the interaction `∏ⱼ |t - √(n / (n + 1)) yⱼ|^β` is at least `exp (β ∑ⱼ log (x - yⱼ) - β / 2)`.
Under the `n`-particle gas the empirical measure of the `yⱼ` concentrates on the semicircle law
`σ`, so `∑ⱼ log (x - yⱼ)` is at least `n (∫ log |x - u| dσ(u) - ε)` with probability tending to
`1` (`TauCeti.Probability.tendsto_betaGasMeasure_sq_div_two_setOf_sum_le`). The semicircle
logarithmic potential off the support
(`TauCeti.Probability.integral_log_abs_sub_semicircleReal_zero_one_of_two_le_abs`) turns
`β / 2 - (β / 4) x² + β ∫ log |x - u| dσ(u)` into `-J_β(x)`. At the edge `x = 2` the bound follows
from the bounds at the points `y > 2` near `2`, as `J_β` is continuous on `[2, ∞)`.

The general statement takes two inputs as hypotheses: the normalized ratio of partition functions
`N⁻¹ log (Z'ₙ / Z_N) → β / 2` (Anderson–Guionnet–Zeitouni, Lemma 2.6.7), and the convergence in
probability of the largest particle of the `n`-particle gas to the edge `2`. At `β = 2` the first is
`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div_two`, and at `β = 1` and
`β = 2` the second is `TauCeti.Probability.tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt`, as
the gas is then the eigenvalue law of the Gaussian orthogonal or unitary ensemble. With both, the
lower bound holds for the gas at `β = 2` and for the largest eigenvalue of the Gaussian unitary
ensemble.

Since the probability in the finite-`N` lower bound is at most `1`, the same bound, with `x ↓ 2`,
shows that `N⁻¹ log (Z'ₙ / Z_N) ≤ β / 2 + o(1)` under the edge input alone
(`TauCeti.Probability.eventually_log_betaGasPartitionFunction_div_le`). This is the upper half of
the limit of the ratio of partition functions, which is completed for every `β > 0` in
`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`.

## Main results

* `TauCeti.Probability.ofReal_mul_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo`: the
  finite-`N` lower bound for the probability that the first particle lies in `(x, x + δ)` and the
  others lie below `M`.
* `TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds`: the local
  large deviation lower bound for the largest particle of the Gaussian beta gas, for every `β > 0`,
  given the two inputs above.
* `TauCeti.Probability.eventually_log_betaGasPartitionFunction_div_le`: the upper half of the
  limit of the ratio of partition functions.
* `TauCeti.Probability.toReal_gaussianLargestEigenvalueRate_eq_integral_log`: the rate through the
  semicircle logarithmic potential, `J_β(x) = (β / 4) x² - β / 2 - β ∫ log |x - u| dσ(u)`.
* `TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_two_of_mem_nhds` and
  `TauCeti.Probability.le_liminf_log_map_iSup_eigenvalues_gaussianEnsemble_two_of_mem_nhds`: the
  local lower bound at `β = 2`, for the gas and for the largest eigenvalue of the GUE.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.2, Theorem 2.6.6 and Lemma 2.6.7.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {β : ℝ}

/-! ### The finite-`N` lower bound -/

/-- The interaction of a particle `t > x` with `n` particles below `M`, for `0 ≤ M < x`, after
the dilation by `c = √(n / (n + 1))`: `∏ⱼ |t - c yⱼ|^β ≥ exp (β (∑ⱼ log (x - yⱼ) - 1 / 2))`. The
dilation costs at most `exp (-β / 2)`, as `n log c ≥ -1 / 2`. -/
private theorem exp_mul_sum_log_sub_le_prod_abs_sub_rpow (hβ : 0 < β) {n : ℕ} {x M t : ℝ}
    (hM : 0 ≤ M) (hMx : M < x) (ht : x < t) {y : Fin n → ℝ} (hy : ∀ j, y j ≤ M) :
    exp (β * (∑ j, log (x - y j) - 1 / 2)) ≤ ∏ j, |t - √(n / (n + 1) : ℝ) * y j| ^ β := by
  set c := √(n / (n + 1) : ℝ)
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc1 : c ≤ 1 := sqrt_le_one.2 (div_le_one_of_le₀ (by linarith) (by positivity))
  have hx : 0 < x := hM.trans_lt hMx
  -- `n log c ≥ -1 / 2`, as `log (n + 1) - 1 / n ≤ log n`.
  have hlogc : -(1 / 2 : ℝ) ≤ n * log c := by
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    have h := log_sub_one_div_le_log (a := n + 1) (by positivity) (Nat.cast_nonneg n) le_rfl
    have h1 : (n : ℝ) * (1 / n) = 1 := by field_simp
    rw [log_sqrt (by positivity), log_div (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
  have hfac (j : Fin n) : exp (β * (log c + log (x - y j))) ≤ |t - c * y j| ^ β := by
    have hn : (0 : ℝ) < n := by have := j.pos; positivity
    have hcpos : 0 < c := sqrt_pos.2 (by positivity)
    have hxy : 0 < x - y j := by linarith [hy j]
    rw [← log_mul hcpos.ne' hxy.ne', mul_comm β, ← rpow_def_of_pos (by positivity)]
    refine rpow_le_rpow (by positivity) ?_ hβ.le
    rw [abs_of_pos (by nlinarith [hy j, ht, hx, hc0, hc1])]
    nlinarith [ht, hx, hc1]
  calc exp (β * (∑ j, log (x - y j) - 1 / 2)) ≤ exp (β * (n * log c + ∑ j, log (x - y j))) := by
        gcongr
        linarith [hlogc]
    _ = ∏ j, exp (β * (log c + log (x - y j))) := by
        rw [← exp_sum, Finset.sum_congr rfl fun j _ ↦ mul_add β _ _, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          mul_add, mul_left_comm]
    _ ≤ ∏ j, |t - c * y j| ^ β :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) fun j _ ↦ hfac j

/-- **The finite-`N` lower bound for the right tail** (Anderson, Guionnet and Zeitouni, proof of
Theorem 2.6.6). Let `β > 0` and `0 ≤ M < x`, and let `E` be a measurable set of
configurations of `n` particles that all lie below `M` and satisfy `a ≤ ∑ⱼ log (x - yⱼ)`. Then the
first particle of the `(n + 1)`-particle Gaussian beta gas lies in `(x, x + δ)` while the others lie
below `M` with probability at least
`(Z' / Z) δ exp (-(β (n + 1) / 4) (x + δ)²) exp (β (a - 1 / 2)) P(E)`, where `Z` is the partition
function of the `(n + 1)`-particle gas, `Z'` that of the `n`-particle gas with potential
`((n + 1) / n) s² / 2`, and `P` the `n`-particle Gaussian gas. -/
theorem ofReal_mul_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo (hβ : 0 < β) {n : ℕ}
    {x M δ a : ℝ} (hM : 0 ≤ M) (hMx : M < x) {E : Set (Fin n → ℝ)}
    (hE : MeasurableSet E) (hEM : ∀ y ∈ E, ∀ j, y j ≤ M)
    (ha : ∀ y ∈ E, a ≤ ∑ j, log (x - y j)) :
    ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) * δ *
          exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) * exp (β * (a - 1 / 2))) *
        betaGasMeasure n β (fun s ↦ s ^ 2 / 2) E ≤
      betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
        {z | z 0 ∈ Ioo x (x + δ) ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, y j ≤ M}} := by
  have hB : MeasurableSet {y : Fin n → ℝ | ∀ j, y j ≤ M} := measurableSet_Iic
  set c := √(n / (n + 1) : ℝ)
  set q := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
    betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)
  have hq : 0 ≤ q := div_nonneg (betaGasPartitionFunction_nonneg _ _ _)
    (betaGasPartitionFunction_nonneg _ _ _)
  -- For `δ ≤ 0` the left side is `0`.
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hq hδ) (exp_pos _).le) (exp_pos _).le), zero_mul]
    exact bot_le
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc1 : c ≤ 1 := sqrt_le_one.2 (div_le_one_of_le₀ (by linarith) (by positivity))
  have hx : 0 < x := hM.trans_lt hMx
  -- The interaction of a particle in `(x, x + δ)` with a configuration of `E`.
  have hkey (y : Fin n → ℝ) (hy : y ∈ E) (t : ℝ) (ht : t ∈ Ioo x (x + δ)) :
      exp (β * (a - 1 / 2)) ≤ ∏ j, |t - c * y j| ^ β :=
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ha y hy]) hβ.le)).trans
      (exp_mul_sum_log_sub_le_prod_abs_sub_rpow hβ hM hMx ht.1 (hEM y hy))
  -- `c yⱼ ≤ M` is a convex combination of `yⱼ ≤ M` and `0 ≤ M`.
  have hsub : E ⊆ (c • ·) ⁻¹' {y : Fin n → ℝ | ∀ j, y j ≤ M} := fun y hy j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg hc0 (sub_nonneg.2 (hEM y hy j)), mul_nonneg (sub_nonneg.2 hc1) hM]
  rw [betaGasMeasure_sq_div_two_setOf_zero_mem_tail_mem hβ measurableSet_Ioo hB]
  calc ENNReal.ofReal (q * δ * exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) * exp (β * (a - 1 / 2))) *
        betaGasMeasure n β (fun s ↦ s ^ 2 / 2) E
      = ∫⁻ _ in Ioo x (x + δ), ENNReal.ofReal (q * exp (-(β * (n + 1) / 4) * (x + δ) ^ 2)) *
          ∫⁻ _ in E, ENNReal.ofReal (exp (β * (a - 1 / 2)))
            ∂betaGasMeasure n β (fun s ↦ s ^ 2 / 2) := by
        rw [setLIntegral_const, setLIntegral_const, volume_Ioo, add_sub_cancel_left,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hq]
        ring
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ mul_le_mul' ?_ ?_
        · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hq)
          refine exp_le_exp.2 ?_
          have : t ^ 2 ≤ (x + δ) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1, hx]) ht.2.le 2
          nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ β * (n + 1))]
        · refine (setLIntegral_mono' hE fun y hy ↦ ENNReal.ofReal_le_ofReal (hkey y hy t ht)).trans
            (lintegral_mono_set hsub)

/-! ### The local lower bound -/

/-- For `2 < M < x`, the truncation `min (log (x + 2)) (log (max (x - u) (x - M)))` is a bounded
continuous minorant of `log (x - u)` on `(-∞, M]`. It agrees with `log |x - u|` on the support
`[-2, 2]` of the semicircle law, so it has the same semicircle integral. -/
private theorem exists_continuous_le_log_sub_integral_semicircleReal_eq {x M : ℝ} (h2M : 2 < M)
    (hMx : M < x) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∃ C, ∀ u, ‖φ u‖ ≤ C) ∧ (∀ u ≤ M, φ u ≤ log (x - u)) ∧
      ∫ u, φ u ∂semicircleReal 0 1 = ∫ u, log |x - u| ∂semicircleReal 0 1 := by
  have hxM : 0 < x - M := by linarith
  refine ⟨fun u ↦ min (log (x + 2)) (log (max (x - u) (x - M))),
    continuous_const.min ((continuous_const.sub continuous_id).max continuous_const |>.log
      fun u ↦ (hxM.trans_le (le_max_right _ _)).ne'),
    ⟨|log (x + 2)| + |log (x - M)|, fun u ↦ ?_⟩, fun u hu ↦ ?_, ?_⟩
  · have h1 : min (log (x + 2)) (log (max (x - u) (x - M))) ≤ log (x + 2) := min_le_left _ _
    have h2 : min (log (x + 2)) (log (x - M)) ≤ min (log (x + 2)) (log (max (x - u) (x - M))) :=
      min_le_min le_rfl (log_le_log hxM (le_max_right _ _))
    have h3 : -(|log (x + 2)| + |log (x - M)|) ≤ min (log (x + 2)) (log (x - M)) :=
      le_min (by linarith [neg_abs_le (log (x + 2)), abs_nonneg (log (x - M))])
        (by linarith [neg_abs_le (log (x - M)), abs_nonneg (log (x + 2))])
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h3.trans h2, by linarith [le_abs_self (log (x + 2)), abs_nonneg (log (x - M))]⟩
  · refine (min_le_right _ _).trans_eq ?_
    rw [max_eq_left (by linarith)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with u hu
    simp only [NNReal.coe_one, sqrt_one, mul_one, zero_sub, zero_add, mem_Icc] at hu
    have hxu : 0 < x - u := by linarith
    rw [max_eq_left (by linarith), min_eq_right (log_le_log hxu (by linarith)), abs_of_pos hxu]

/-- The exponent of the finite-`N` lower bound, normalized by `N = n + 1`: for
`r = N⁻¹ log q + N⁻¹ (log δ - β / 2 + log (1 / 2)) + β a n / N - (β / 4) (x + δ)²`,
`exp (N r) = q δ exp (-(β N / 4) (x + δ)²) exp (β (n a - 1 / 2)) / 2`. -/
private theorem exp_div_inv_natCast_add_one_eq {n : ℕ} {q δ a x : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    exp ((log q / (n + 1) + (log δ - β / 2 + log (1 / 2)) / (n + 1) + β * a * (n / (n + 1)) -
        β / 4 * (x + δ) ^ 2) / (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) =
      q * δ * exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) * exp (β * (n * a - 1 / 2)) * (1 / 2) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hlin : (log q / (n + 1) + (log δ - β / 2 + log (1 / 2)) / (n + 1) +
      β * a * (n / (n + 1)) - β / 4 * (x + δ) ^ 2) * (n + 1) = log q + log δ + log (1 / 2) +
        (-(β * (n + 1) / 4) * (x + δ) ^ 2) + β * (n * a - 1 / 2) := by
    field_simp
    ring
  rw [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, div_inv_eq_mul, hlin,
    exp_add, exp_add, exp_add, exp_add, exp_log hq, exp_log hδ, exp_log (by norm_num)]
  ring

/-- The good event of the bound for one particle above the bulk. Under the edge input, for `2 < M`
and a bounded continuous `φ` with `a < ∫ φ dσ`, the `n` particles of the Gaussian gas all lie below
`M` and satisfy `n a < ∑ⱼ φ (yⱼ)` with probability at least `1 / 2` for large `n`: some particle
exceeds `M`, or the linear statistic of `φ` is at most `n a`, with probability tending to `0`. -/
private theorem eventually_one_half_le_betaGasMeasure_sq_div_two_setOf_forall_le (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    {M : ℝ} (h2M : 2 < M) {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ u, ‖φ u‖ ≤ C)
    {a : ℝ} (ha : a < ∫ u, φ u ∂semicircleReal 0 1) :
    ∀ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤
      betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | (∀ j, y j ≤ M) ∧ n * a < ∑ j, φ (y j)} := by
  have (n : ℕ) : IsProbabilityMeasure (betaGasMeasure n β fun s ↦ s ^ 2 / 2) :=
    isProbabilityMeasure_betaGasMeasure n β _ (integrable_betaGasWeight_quadratic n hβ)
  set A : ∀ n : ℕ, Set (Fin n → ℝ) := fun n ↦ {y | ∃ j, M < y j} ∪ {y | ∑ j, φ (y j) ≤ n * a}
  have hA : Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2) (A n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using
        (hedge M h2M).add (tendsto_betaGasMeasure_sq_div_two_setOf_sum_le hβ hφ hC ha))
      (fun _ ↦ bot_le) fun _ ↦ measure_union_le _ _
  filter_upwards [(tendsto_order.1 hA).2 (1 / 2) (by norm_num)] with n hn
  have hcompl : (A n)ᶜ = {y : Fin n → ℝ | (∀ j, y j ≤ M) ∧ n * a < ∑ j, φ (y j)} := by
    ext y
    simp [A, not_exists, not_lt]
  have hAm : MeasurableSet (A n) :=
    (by measurability : MeasurableSet {y : Fin n → ℝ | ∃ j, M < y j}).union
      (measurableSet_le (by fun_prop) measurable_const)
  rw [← hcompl, prob_compl_eq_one_sub hAm]
  calc (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
    _ ≤ 1 - betaGasMeasure n β (fun s ↦ s ^ 2 / 2) (A n) := tsub_le_tsub_left hn.le 1

/-- **The lower bound for one particle above the bulk, eventually.** Under the edge input of
`TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds`, for
`2 < M < x` and `ε > 0`, eventually in `n` the first of `n + 1` particles lies in `(x, x + δ)`
while the others lie below `M` with probability at least
`(Z' / Z) δ exp (-(β (n + 1) / 4) (x + δ)²) exp (β (n (∫ log |x - u| dσ(u) - ε) - 1 / 2)) / 2`: the
finite-`N` lower bound applies on the good event, which has probability at least `1 / 2`. -/
private theorem eventually_ofReal_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    {x M δ ε : ℝ} (h2M : 2 < M) (hMx : M < x) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
          betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) * δ *
            exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) *
              exp (β * (n * ((∫ u, log |x - u| ∂semicircleReal 0 1) - ε) - 1 / 2)) * (1 / 2)) ≤
        betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
          {z | z 0 ∈ Ioo x (x + δ) ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, y j ≤ M}} := by
  obtain ⟨φ, hφc, ⟨C, hφb⟩, hφle, hφσ⟩ :=
    exists_continuous_le_log_sub_integral_semicircleReal_eq h2M hMx
  set I := ∫ u, log |x - u| ∂semicircleReal 0 1
  have hgood := eventually_one_half_le_betaGasMeasure_sq_div_two_setOf_forall_le hβ hedge h2M hφc
    hφb (a := I - ε) (by rw [hφσ]; linarith)
  filter_upwards [hgood] with n hn
  have hmain := ofReal_mul_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo hβ (δ := δ)
    (a := n * (I - ε)) (E := {y : Fin n → ℝ | (∀ j, y j ≤ M) ∧ n * (I - ε) < ∑ j, φ (y j)})
    (by linarith) hMx (by measurability) (fun y hy ↦ hy.1)
    fun y hy ↦ hy.2.le.trans (Finset.sum_le_sum fun j _ ↦ hφle _ (hy.1 j))
  rw [ENNReal.ofReal_mul' (by norm_num), ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]
  exact (mul_le_mul_of_nonneg_left hn bot_le).trans hmain

/-- **The asymptotic lower bound for one particle above the bulk.** Under the two inputs of
`TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds`, for `2 < M < x`,
`δ > 0` and `ε > 0`, the probability that the first of `N = n + 1` particles lies in `(x, x + δ)`
while the others lie below `M` is at least
`exp (N (β / 2 - (β / 4) (x + δ)² + β (∫ log |x - u| dσ(u) - ε)) + o(N))`. -/
private theorem le_liminf_log_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo (hβ : 0 < β)
    (hZ : Tendsto (fun n : ℕ ↦
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1)) atTop (𝓝 (β / 2)))
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    {x M δ ε : ℝ} (h2M : 2 < M) (hMx : M < x) (hδ : 0 < δ) (hε : 0 < ε) :
    ((β / 2 - β / 4 * (x + δ) ^ 2 +
        β * ((∫ u, log |x - u| ∂semicircleReal 0 1) - ε) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
          {z | z 0 ∈ Ioo x (x + δ) ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, y j ≤ M}})) atTop := by
  set I := ∫ u, log |x - u| ∂semicircleReal 0 1
  -- The normalized logarithm of the eventual lower bound is `r n`.
  set r : ℕ → ℝ := fun n ↦
    log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1) +
      (log δ - β / 2 + log (1 / 2)) / (n + 1) + β * (I - ε) * (n / (n + 1)) -
        β / 4 * (x + δ) ^ 2 with hr_def
  have hr : Tendsto r atTop (𝓝 (β / 2 - β / 4 * (x + δ) ^ 2 + β * (I - ε))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (log δ - β / 2 + log (1 / 2)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (β * (I - ε))
    convert ((hZ.add h1).add h2).sub_const (β / 4 * (x + δ) ^ 2) using 2
    ring
  refine TauCeti.ENNReal.le_liminf_coe_mul_log_of_ofReal_exp_div_le
    (.of_forall fun n ↦ by positivity)
    ((eventually_ofReal_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo hβ hedge h2M hMx hε
      (δ := δ)).mono fun n hn ↦ le_of_eq_of_le ?_ hn) hr
  have hq : 0 < betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
      betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) :=
    div_pos (betaGasPartitionFunction_const_mul_sq_div_two_pos n hβ)
      (betaGasPartitionFunction_pos_of_integrable (n + 1) β _
        (integrable_betaGasWeight_quadratic (n + 1) hβ))
  simp only [hr_def]
  rw [exp_div_inv_natCast_add_one_eq hq hδ]

/-- The exponent `(β / 4) (x + δ)² - β (∫ log |x - u| dσ(u) - ε)` of the bound on the ratio of
partition functions, at `δ = ε = x - 2`, tends to `β / 2` as `x ↓ 2`: the semicircle logarithmic
potential is continuous at the edge `2`, where it equals `1 / 2`. -/
private theorem tendsto_sq_sub_integral_log_abs_sub :
    Tendsto (fun x : ℝ ↦ β / 4 * (x + (x - 2)) ^ 2 -
      β * ((∫ u, log |x - u| ∂semicircleReal 0 1) - (x - 2))) (𝓝[>] 2) (𝓝 (β / 2)) := by
  set F : ℝ → ℝ := fun x ↦ x ^ 2 / 4 - 1 / 2 - |x| * √(x ^ 2 - 4) / 4 +
    log ((|x| + √(x ^ 2 - 4)) / 2) with hF_def
  have hF : ContinuousAt F 2 :=
    (by fun_prop : ContinuousAt (fun x : ℝ ↦ x ^ 2 / 4 - 1 / 2 - |x| * √(x ^ 2 - 4) / 4) 2).add
      (ContinuousAt.log (by fun_prop) (by norm_num))
  have hF2 : F 2 = 1 / 2 := by
    simp only [hF_def]
    norm_num
  have hI : Tendsto (fun x : ℝ ↦ ∫ u, log |x - u| ∂semicircleReal 0 1) (𝓝[>] 2) (𝓝 (1 / 2)) := by
    refine (hF2 ▸ hF.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 2 < x)
    rw [integral_log_abs_sub_semicircleReal_zero_one_of_two_le_abs
      (by rw [abs_of_pos (by linarith)]; linarith)]
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 2) (𝓝 2) := tendsto_id.mono_left nhdsWithin_le_nhds
  convert (((hid.add (hid.sub_const 2)).pow 2).const_mul (β / 4)).sub
    ((hI.sub (hid.sub_const 2)).const_mul β) using 2
  ring

/-- **The ratio of partition functions is at most `β / 2 + o(1)`** (Anderson, Guionnet and
Zeitouni, Lemma 2.6.7, upper half). Let `β > 0`, and assume that the largest particle of the
`n`-particle Gaussian beta gas exceeds any `M > 2` with probability tending to `0`. Then for every
`η > 0`, eventually `N⁻¹ log (Z'ₙ / Z_N) ≤ β / 2 + η`, where `Z_N` is the partition function of the
`N = n + 1`-particle Gaussian gas and `Z'ₙ` that of the `n`-particle gas with potential
`((n + 1) / n) s² / 2`. The probability in the eventual lower bound for one particle in
`(x, x + δ)` is at most `1`, which bounds `Z'ₙ / Z_N` above by
`exp (N ((β / 4) (x + δ)² - β (∫ log |x - u| dσ(u) - ε)) + o(N))`; this exponent tends to `β / 2`
as `x ↓ 2` and `δ, ε ↓ 0`. -/
theorem eventually_log_betaGasPartitionFunction_div_le (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1) ≤ β / 2 + η := by
  -- Choose `x > 2` with `(β / 4) (x + δ)² - β (I(x) - ε) < β / 2 + η` for `δ = ε = x - 2`.
  obtain ⟨x, hgx, hx⟩ := ((tendsto_order.1 (tendsto_sq_sub_integral_log_abs_sub (β := β))).2
    (β / 2 + η) (by linarith)).and self_mem_nhdsWithin |>.exists
  set I := ∫ u, log |x - u| ∂semicircleReal 0 1
  set δ := x - 2
  have hδ : 0 < δ := sub_pos.2 hx
  set s : ℕ → ℝ := fun n ↦ (log 2 - log δ + β / 2) / (n + 1) + β / 4 * (x + δ) ^ 2 -
    β * (I - δ) * (n / (n + 1)) with hs_def
  have hs : Tendsto s atTop (𝓝 (β / 4 * (x + δ) ^ 2 - β * (I - δ))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (log 2 - log δ + β / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (β * (I - δ))
    convert (h1.add_const (β / 4 * (x + δ) ^ 2)).sub h2 using 2
    simp
  filter_upwards [eventually_ofReal_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo hβ hedge
    (x := x) (M := (2 + x) / 2) (δ := δ) (by linarith) (by linarith) hδ,
    (tendsto_order.1 hs).2 _ hgx] with n hn hsn
  have : IsProbabilityMeasure (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2) :=
    isProbabilityMeasure_betaGasMeasure (n + 1) β _ (integrable_betaGasWeight_quadratic (n + 1) hβ)
  set q := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
    betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)
  have hq : 0 < q :=
    div_pos (betaGasPartitionFunction_const_mul_sq_div_two_pos n hβ)
      (betaGasPartitionFunction_pos_of_integrable (n + 1) β _
        (integrable_betaGasWeight_quadratic (n + 1) hβ))
  -- The probability in the lower bound is at most `1`.
  have hle := ENNReal.ofReal_le_one.1 (hn.trans prob_le_one)
  have hlog := log_nonpos (by positivity) hle
  rw [log_mul (by positivity) (by norm_num), log_mul (by positivity) (exp_pos _).ne',
    log_mul (by positivity) (exp_pos _).ne', log_mul hq.ne' hδ.ne', log_exp, log_exp,
    one_div, log_inv] at hlog
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hsn' : s n * (n + 1) = log 2 - log δ + β / 2 + β / 4 * (x + δ) ^ 2 * (n + 1) -
      β * (I - δ) * n := by
    simp only [hs_def]
    field_simp
  rw [div_le_iff₀ hn1]
  nlinarith [mul_le_mul_of_nonneg_right hsn.le hn1.le]

/-- `-J_β(x) = β / 2 - (β / 4) x² + β ∫ log |x - u| dσ(u)` for `x ≥ 2`, as real numbers: the rate
`J_β(x)` is the excess of the effective potential `(β / 2) (x² / 2 - 2 ∫ log |x - u| dσ(u))` over
its value `β / 2` on the support of the semicircle law `σ`. -/
private theorem neg_toReal_gaussianLargestEigenvalueRate_eq {x : ℝ} (hx : 2 ≤ x) :
    -(β / 4 * (x * √(x ^ 2 - 4) - 4 * arcosh (x / 2))) =
      β / 2 - β / 4 * x ^ 2 + β * ∫ u, log |x - u| ∂semicircleReal 0 1 := by
  have h := integral_log_abs_sub_semicircleReal_zero_one_of_two_le_abs
    (show 2 ≤ |x| by rwa [abs_of_nonneg (by linarith)])
  rw [abs_of_nonneg (by linarith)] at h
  have hsq : √((x / 2) ^ 2 - 1) = √(x ^ 2 - 4) / 2 := by
    rw [show (x / 2) ^ 2 - 1 = (x ^ 2 - 4) / 2 ^ 2 by ring, sqrt_div' _ (by positivity),
      sqrt_sq (by norm_num)]
  have harc : arcosh (x / 2) = log ((x + √(x ^ 2 - 4)) / 2) := by
    rw [arcosh, hsq, add_div]
  rw [h, harc]
  ring

/-- **The rate through the semicircle logarithmic potential.** For `β ≥ 0` and `x ≥ 2`,
`J_β(x) = (β / 4) x² - β / 2 - β ∫ log |x - u| dσ(u)`, where `σ` is the standard semicircle law:
`J_β(x)` is the excess of the effective potential `(β / 2) (x² / 2 - 2 ∫ log |x - u| dσ(u))` over
its value `β / 2` on the support of `σ`. -/
theorem toReal_gaussianLargestEigenvalueRate_eq_integral_log (hβ : 0 ≤ β) {x : ℝ} (hx : 2 ≤ x) :
    (gaussianLargestEigenvalueRate β x).toReal =
      β / 4 * x ^ 2 - β / 2 - β * ∫ u, log |x - u| ∂semicircleReal 0 1 := by
  have h := neg_toReal_gaussianLargestEigenvalueRate_eq (β := β) hx
  have hle := mul_le_mul_of_nonneg_left (integral_log_abs_sub_semicircleReal_zero_one_le x) hβ
  rw [gaussianLargestEigenvalueRate_eq_arcosh hx, ENNReal.toReal_ofReal (by linarith)]
  linarith

/-- **The local lower bound above the edge.** For `x > 2`, under the two inputs of
`TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds`, let one particle
lie in `(x, x + δ)` and the others below `M = (2 + x) / 2`, and let `δ` and `ε` tend to `0` in the
bound for one particle above the bulk. -/
private theorem le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_two_lt (hβ : 0 < β)
    (hZ : Tendsto (fun n : ℕ ↦
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1)) atTop (𝓝 (β / 2)))
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    {x : ℝ} (hx : 2 < x) {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    -(gaussianLargestEigenvalueRate β x : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i) U))
        atTop := by
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hU
  rw [Real.ball_eq_Ioo] at hball
  set I := ∫ u, log |x - u| ∂semicircleReal 0 1
  rw [gaussianLargestEigenvalueRate_eq_arcosh hx.le, EReal.coe_ennreal_ofReal]
  refine le_trans (EReal.neg_le_neg_iff.2 (EReal.coe_le_coe_iff.2 (le_max_left _ 0))) ?_
  rw [← EReal.coe_neg, neg_toReal_gaussianLargestEigenvalueRate_eq hx.le]
  set δ : ℕ → ℝ := fun k ↦ η / 2 * (1 / ((k : ℝ) + 1))
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (η / 2)
    rwa [mul_zero] at this
  have hlim : Tendsto (fun k ↦ ((β / 2 - β / 4 * (x + δ k) ^ 2 + β * (I - ε k) : ℝ) : EReal))
      atTop (𝓝 ((β / 2 - β / 4 * x ^ 2 + β * I : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have h := (((tendsto_const_nhds (x := x)).add hδ).pow 2).const_mul (β / 4)
    have h' := ((tendsto_const_nhds (x := I)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul β
    simpa [ε] using ((tendsto_const_nhds (x := β / 2)).sub h).add h'
  refine le_of_tendsto' hlim fun k ↦ ?_
  have hδk : 0 < δ k := by positivity
  have hδη : δ k ≤ η / 2 := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    simp only [δ]
    nlinarith
  refine (le_liminf_log_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo hβ hZ hedge
    (M := (2 + x) / 2) (by linarith) (by linarith) hδk (by positivity)).trans
    (TauCeti.ENNReal.liminf_coe_mul_log_mono (.of_forall fun n ↦ (measure_mono fun z hz ↦ ?_).trans
      (Measure.le_map_apply (Measurable.iSup measurable_pi_apply).aemeasurable U)))
  -- The first particle is the largest one, and it lies in `U`.
  obtain ⟨hz0, hzt⟩ := hz
  have hsup : ⨆ i, z i = z 0 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (le_ciSup (finite_range z).bddAbove 0)
    refine Fin.cases le_rfl (fun j ↦ ?_) i
    exact (hzt j).trans (by linarith [hz0.1])
  rw [mem_preimage, hsup]
  exact hball ⟨by linarith [hz0.1], by linarith [hz0.2]⟩

/-- **The local lower bound of the large deviations of the largest particle** (Anderson, Guionnet
and Zeitouni, Theorem 2.6.6, lower bound). Let `β > 0`, and assume the following two inputs: the
normalized ratio `N⁻¹ log (Z'ₙ / Z_N)` of the partition function of the `n`-particle gas with
potential `((n + 1) / n) s² / 2` to that of the `N = n + 1`-particle Gaussian gas tends to `β / 2`
(their Lemma 2.6.7), and the largest particle of the `n`-particle Gaussian gas exceeds any `M > 2`
with probability tending to `0`. Then for every `x` and every neighbourhood `U` of `x`, the largest
of the `N` particles lies in `U` with probability at least `exp (-N J_β(x) + o(N))`, where
`J_β = TauCeti.Probability.gaussianLargestEigenvalueRate β`. This is the lower-bound hypothesis
`hlower` of `TauCeti.Probability.hasWeakLDP_of_forall_nhds`. -/
theorem le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds (hβ : 0 < β)
    (hZ : Tendsto (fun n : ℕ ↦
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1)) atTop (𝓝 (β / 2)))
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    {x : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    -(gaussianLargestEigenvalueRate β x : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i) U))
        atTop := by
  rcases lt_trichotomy x 2 with hx | rfl | hx
  · simp [gaussianLargestEigenvalueRate_of_lt hx]
  · -- At the edge, approach `2` from the right: `J_β` is continuous on `[2, ∞)`, and `U` is a
    -- neighbourhood of every point close enough to `2`.
    refine le_of_tendsto ((continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto
      _).comp ((continuousOn_gaussianLargestEigenvalueRate β 2 self_mem_Ici).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (interior_mem_nhds.2 hU)]
      with y hy hyU
    exact le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_two_lt hβ hZ hedge hy
      (mem_interior_iff_mem_nhds.1 hyU)
  · exact le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_two_lt hβ hZ hedge hx hU

/-! ### The Gaussian unitary ensemble: `β = 2` -/

/-- **The local lower bound of the large deviations of the largest particle at `β = 2`**
(Anderson, Guionnet and Zeitouni, Theorem 2.6.6, lower bound). For the Gaussian beta gas of
`N = n + 1` particles at `β = 2`, every `x` and every neighbourhood `U` of `x`, the largest particle
lies in `U` with probability at least `exp (-N J₂(x) + o(N))`, where
`J₂ = TauCeti.Probability.gaussianLargestEigenvalueRate 2`. -/
theorem le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_two_of_mem_nhds {x : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 x) :
    -(gaussianLargestEigenvalueRate 2 x : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) 2 fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i) U))
        atTop :=
  le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds two_pos
    (by simpa using tendsto_log_betaGasPartitionFunction_sq_div_two_div_two)
    (fun _ hM ↦ by
      simpa using tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt (β := 2) (Or.inr rfl) hM) hU

/-- **The local lower bound of the large deviations of the largest eigenvalue of the GUE**
(Anderson, Guionnet and Zeitouni, Theorem 2.6.6, lower bound). Let `G n` be arrays with
independent standard Gaussian coordinates, and let `λ_max` be the largest eigenvalue of
`gaussianEnsemble 2 N (G n)`, `N = n + 1`, which is the Gaussian unitary ensemble. For every `x`
and every neighbourhood `U` of `x`, `λ_max` lies in `U` with probability at least
`exp (-N J₂(x) + o(N))`, where `J₂ = TauCeti.Probability.gaussianLargestEigenvalueRate 2`. -/
theorem le_liminf_log_map_iSup_eigenvalues_gaussianEnsemble_two_of_mem_nhds {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) {x : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 x) :
    -(gaussianLargestEigenvalueRate 2 x : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((P.map fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble 2 (n + 1) (G n ω)).eigenvalues i) U))
        atTop := by
  refine (le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_two_of_mem_nhds hU).trans_eq
    (liminf_congr (.of_forall fun n ↦ ?_))
  rw [(hasLaw_iSup_eigenvalues_gaussianEnsemble (Or.inr rfl) (hG n)).map_eq, Nat.cast_ofNat]

end TauCeti.Probability
