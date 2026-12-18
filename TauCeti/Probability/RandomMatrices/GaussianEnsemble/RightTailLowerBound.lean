/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.Principle
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalueRate
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Data.Nat.Factorial.SuperFactorial
import TauCeti.Probability.Distributions.BetaGas.OneParticle
import TauCeti.Probability.Distributions.BetaGas.Semicircle
import TauCeti.Probability.Distributions.Semicircle.LogPotential
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.EdgeLimit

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
`1`. The semicircle logarithmic potential off the support
(`TauCeti.Probability.integral_log_abs_sub_semicircleReal_zero_one_of_two_le_abs`) turns
`β / 2 - (β / 4) x² + β ∫ log |x - u| dσ(u)` into `-J_β(x)`.

Two inputs are not yet available for every `β`, and the general statement assumes them: the
normalized ratio of partition functions `N⁻¹ log (Z'ₙ / Z_N) → β / 2` (Anderson–Guionnet–Zeitouni,
Lemma 2.6.7), and the convergence of the largest particle of the `n`-particle gas to the edge `2`
in probability. The second is proved here at `β = 1` and `β = 2`: the gas is then the eigenvalue
law of the Gaussian orthogonal or unitary ensemble, whose largest eigenvalue tends to `2`
(`TauCeti.Probability.tendsto_measure_le_abs_eigenvalues₀_zero_gaussianEnsemble_sub_two`). The
first is proved here at `β = 2`, where the partition function is explicit
(`TauCeti.Probability.hermiteBetaPartition_two`) and Stirling's formula evaluates the ratio. So the
lower bound holds unconditionally for the Gaussian unitary ensemble; for the Gaussian orthogonal
ensemble only the ratio at `β = 1` is missing.

## Main results

* `TauCeti.Probability.ofReal_mul_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo`: the
  finite-`N` lower bound for the probability that the first particle lies in `(x, x + δ)` and the
  others lie below `M`.
* `TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds`: the local
  large deviation lower bound for the largest particle of the Gaussian beta gas, for every `β > 0`,
  given the two inputs above.
* `TauCeti.Probability.tendsto_log_betaGasPartitionFunction_two_div`: at `β = 2`,
  `N⁻¹ log (Z'ₙ / Z_N) → 1`.
* `TauCeti.Probability.tendsto_betaGasMeasure_setOf_exists_lt`: at `β = 1` and `β = 2` the
  largest particle exceeds any `M > 2` with probability tending to `0`.
* `TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_two_of_mem_nhds` and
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

/-- `n log √(n / (n + 1)) ≥ -1 / 2`: the dilation relating the rescaled and the standard Gaussian
gases costs at most the factor `exp (-1 / 2)` in a product of `n` terms. -/
private theorem neg_one_div_two_le_mul_log_sqrt (n : ℕ) :
    -(1 / 2 : ℝ) ≤ n * log √(n / (n + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  have hn0 : (0 : ℝ) < n := by positivity
  have h1 : log ((n + 1) / n) ≤ (n + 1) / n - 1 := log_le_sub_one_of_pos (by positivity)
  have h2 : log (n / (n + 1)) = -log ((n + 1) / n) := by rw [← log_inv, inv_div]
  have h3 : (n : ℝ) * ((n + 1) / n - 1) = 1 := by field_simp; ring
  rw [log_sqrt (by positivity), h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hn0.le]

/-- **The finite-`N` lower bound for the right tail** (Anderson, Guionnet and Zeitouni, proof of
Theorem 2.6.6). Let `β > 0`, `0 ≤ M < x` and `δ > 0`, and let `E` be a measurable set of
configurations of `n` particles that all lie below `M` and satisfy `a ≤ ∑ⱼ log (x - yⱼ)`. Then the
first particle of the `(n + 1)`-particle Gaussian beta gas lies in `(x, x + δ)` while the others lie
below `M` with probability at least
`(Z' / Z) δ exp (-(β (n + 1) / 4) (x + δ)²) exp (β (a - 1 / 2)) P(E)`, where `Z` is the partition
function of the `(n + 1)`-particle gas, `Z'` that of the `n`-particle gas with potential
`((n + 1) / n) s² / 2`, and `P` the `n`-particle Gaussian gas. -/
theorem ofReal_mul_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo (hβ : 0 < β) {n : ℕ}
    {x M δ a : ℝ} (hM : 0 ≤ M) (hMx : M < x) (hδ : 0 < δ) {E : Set (Fin n → ℝ)}
    (hE : MeasurableSet E) (hEM : ∀ y ∈ E, ∀ j, y j ≤ M)
    (ha : ∀ y ∈ E, a ≤ ∑ j, log (x - y j)) :
    ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) * δ *
          exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) * exp (β * (a - 1 / 2))) *
        betaGasMeasure n β (fun s ↦ s ^ 2 / 2) E ≤
      betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
        {z | z 0 ∈ Ioo x (x + δ) ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, y j ≤ M}} := by
  have hB : MeasurableSet {y : Fin n → ℝ | ∀ j, y j ≤ M} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply j) measurable_const
  set c := √(n / (n + 1) : ℝ)
  set q := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
    betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)
  have hq : 0 ≤ q := div_nonneg (betaGasPartitionFunction_nonneg _ _ _)
    (betaGasPartitionFunction_nonneg _ _ _)
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc1 : c ≤ 1 := sqrt_le_one.2 (div_le_one_of_le₀ (by linarith) (by positivity))
  have hx : 0 < x := hM.trans_lt hMx
  -- The interaction of a particle in `(x, x + δ)` with a configuration of `E`.
  have hkey (y : Fin n → ℝ) (hy : y ∈ E) (t : ℝ) (ht : t ∈ Ioo x (x + δ)) :
      exp (β * (a - 1 / 2)) ≤ ∏ j, |t - c * y j| ^ β := by
    have hfac (j : Fin n) : exp (β * (log c + log (x - y j))) ≤ |t - c * y j| ^ β := by
      have hn : (0 : ℝ) < n := by have := j.pos; positivity
      have hcpos : 0 < c := sqrt_pos.2 (by positivity)
      have hxy : 0 < x - y j := by linarith [hEM y hy j]
      rw [← log_mul hcpos.ne' hxy.ne', mul_comm β, ← rpow_def_of_pos (by positivity)]
      refine rpow_le_rpow (by positivity) ?_ hβ.le
      rw [abs_of_pos (by nlinarith [hEM y hy j, ht.1, hx])]
      nlinarith [ht.1, hx]
    calc exp (β * (a - 1 / 2)) ≤ exp (β * (n * log c + ∑ j, log (x - y j))) := by
          gcongr
          linarith [neg_one_div_two_le_mul_log_sqrt n, ha y hy]
      _ = ∏ j, exp (β * (log c + log (x - y j))) := by
          rw [← exp_sum, Finset.sum_congr rfl fun j _ ↦ mul_add β _ _, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
            mul_add, mul_left_comm]
      _ ≤ ∏ j, |t - c * y j| ^ β :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) fun j _ ↦ hfac j
  have hsub : E ⊆ (c • ·) ⁻¹' {y : Fin n → ℝ | ∀ j, y j ≤ M} := fun y hy j ↦ by
    have := hEM y hy j
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt (y j) 0 with h | h
    · nlinarith [h]
    · nlinarith [h]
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
          have : t ^ 2 ≤ (x + δ) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2.le 2
          nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ β * (n + 1))]
        · refine (setLIntegral_mono' hE fun y hy ↦ ENNReal.ofReal_le_ofReal (hkey y hy t ht)).trans
            (lintegral_mono_set hsub)

/-! ### The local lower bound -/

/-- Events whose probabilities tend to `0` leave, eventually, a complement of probability at least
`1 / 2` under a probability measure. -/
private theorem eventually_one_half_le_measure_compl {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {P : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (P n)] {A B : ∀ n, Set (α n)}
    (hA : Tendsto (fun n ↦ P n (A n)) atTop (𝓝 0)) (hB : Tendsto (fun n ↦ P n (B n)) atTop (𝓝 0))
    (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n)) :
    ∀ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤ P n (A n ∪ B n)ᶜ := by
  have h := (tendsto_order.1 (by simpa using hA.add hB)).2 (1 / 2 : ℝ≥0∞) (by norm_num)
  filter_upwards [h] with n hn
  rw [prob_compl_eq_one_sub ((hAm n).union (hBm n))]
  calc (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
    _ ≤ 1 - P n (A n ∪ B n) := tsub_le_tsub_left ((measure_union_le _ _).trans hn.le) 1

/-- The Gaussian beta gas is a probability measure for `β > 0`: it is the Hermite beta
ensemble. -/
private theorem isProbabilityMeasure_betaGasMeasure_sq_div_two (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (betaGasMeasure n β fun s ↦ s ^ 2 / 2) :=
  betaGasMeasure_quadratic_eq_hermite n β ▸ isProbabilityMeasure_hermiteBetaEnsemble hβ n

/-- The bounds `exp (-c N²)`, `N = n + 1`, of the concentration estimates tend to `0` for
`c > 0`. -/
private theorem tendsto_ofReal_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ ENNReal.ofReal (exp (-c * ((m + 1 : ℝ) ^ 2)))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal (tendsto_exp_atBot.comp ?_)
  refine tendsto_atBot_mono (fun m ↦ ?_) (tendsto_neg_atTop_atBot.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc))
  have : (m : ℝ) ≤ (m + 1) ^ 2 := by nlinarith
  simp only [Function.comp_apply]
  nlinarith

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
  have := isProbabilityMeasure_betaGasMeasure_sq_div_two hβ
  set I := ∫ u, log |x - u| ∂semicircleReal 0 1
  -- A bounded continuous minorant of `log (x - u)` on `(-∞, M]`, exact on the support `[-2, 2]`.
  set φ : ℝ → ℝ := fun u ↦ min (log (x + 2)) (log (max (x - u) (x - M)))
  have hxM : 0 < x - M := by linarith
  have hφc : Continuous φ :=
    continuous_const.min ((continuous_const.sub continuous_id).max continuous_const |>.log
      fun u ↦ (hxM.trans_le (le_max_right _ _)).ne')
  have hφb (u : ℝ) : ‖φ u‖ ≤ |log (x + 2)| + |log (x - M)| := by
    have h1 : φ u ≤ log (x + 2) := min_le_left _ _
    have h2 : min (log (x + 2)) (log (x - M)) ≤ φ u :=
      min_le_min le_rfl (log_le_log hxM (le_max_right _ _))
    have h3 : -(|log (x + 2)| + |log (x - M)|) ≤ min (log (x + 2)) (log (x - M)) :=
      le_min (by linarith [neg_abs_le (log (x + 2)), abs_nonneg (log (x - M))])
        (by linarith [neg_abs_le (log (x - M)), abs_nonneg (log (x + 2))])
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h3.trans h2, by linarith [le_abs_self (log (x + 2)), abs_nonneg (log (x - M))]⟩
  have hφle (u : ℝ) (hu : u ≤ M) : φ u ≤ log (x - u) := by
    refine (min_le_right _ _).trans_eq ?_
    rw [max_eq_left (by linarith)]
  have hφσ : ∫ u, φ u ∂semicircleReal 0 1 = I := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with u hu
    simp only [NNReal.coe_one, sqrt_one, mul_one, zero_sub, zero_add, mem_Icc] at hu
    have hxu : 0 < x - u := by linarith
    simp only [φ]
    rw [max_eq_left (by linarith), min_eq_right (log_le_log hxu (by linarith)),
      abs_of_pos hxu]
  -- The empirical measures stay in the weakly open set `{ν | I - ε < ∫ φ dν}`.
  set W : Set (ProbabilityMeasure ℝ) := {ν | I - ε < ∫ u, φ u ∂(ν : Measure ℝ)}
  have hW : IsOpen W := isOpen_lt continuous_const
    (ProbabilityMeasure.continuous_integral_of_continuous_of_norm_le _ hφc hφb)
  obtain ⟨c, hc, hconc⟩ := exists_eventually_betaGasMeasure_compl_le (V := fun s ↦ s ^ 2 / 2)
    (β := β) (by fun_prop) tendsto_logarithmicConfinement_sq_div_two
    (integrable_exp_neg_mul_sq_div_two hβ) hW fun μ hμ ↦ by
      rw [isMinOn_logarithmicEnergy_sq_div_two_iff.1 hμ]
      change I - ε < ∫ u, φ u ∂semicircleReal 0 1
      linarith
  set A1 : ∀ n : ℕ, Set (Fin n → ℝ) := fun n ↦ {y | ∃ j, M < y j}
  set A2 : ∀ n : ℕ, Set (Fin n → ℝ) := fun n ↦ {y | ∑ j, φ (y j) ≤ n * (I - ε)}
  have hA1m (n : ℕ) : MeasurableSet (A1 n) := by
    simp only [A1, ofPred_exists]
    exact MeasurableSet.iUnion fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  have hA2m (n : ℕ) : MeasurableSet (A2 n) :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ hφc.measurable.comp (measurable_pi_apply j))
      measurable_const
  have hA2 : Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2) (A2 n)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_ofReal_exp_neg_mul_sq hc)
      (.of_forall fun _ ↦ bot_le) (hconc.mono fun m hm ↦ le_trans ?_ hm)
    refine (measure_mono fun y hy ↦ ?_).trans
      (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable _)
    simp only [A2, mem_ofPred_eq] at hy
    simp only [W, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_lt]
    rw [integral_empiricalMeasureOfFintype_of_measurableSingletonClass, Fintype.card_fin,
      smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
    push_cast at hy ⊢
    linarith
  have hgood := eventually_one_half_le_measure_compl (P := fun n ↦ betaGasMeasure n β
    (fun s ↦ s ^ 2 / 2)) (hedge M h2M) hA2 hA1m hA2m
  -- The exponential lower bound.
  set r : ℕ → ℝ := fun n ↦
    log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1) +
      (log δ - β / 2 + log (1 / 2)) / (n + 1) + β * (I - ε) * (n / (n + 1)) - β / 4 * (x + δ) ^ 2
  have hr : Tendsto r atTop (𝓝 (β / 2 - β / 4 * (x + δ) ^ 2 + β * (I - ε))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (log δ - β / 2 + log (1 / 2)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h2 := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (β * (I - ε))
    convert ((hZ.add h1).add h2).sub_const (β / 4 * (x + δ) ^ 2) using 2
    ring
  refine TauCeti.ENNReal.le_liminf_coe_mul_log_of_ofReal_exp_div_le
    (.of_forall fun n ↦ by positivity)
    (hgood.mono fun n hn ↦ ?_) hr
  have hZ' := betaGasPartitionFunction_const_mul_sq_div_two_pos n hβ
  have hZ0 := betaGasPartitionFunction_pos_of_integrable (n + 1) β _
    (integrable_betaGasWeight_quadratic (n + 1) hβ)
  have hcompl : (A1 n ∪ A2 n)ᶜ =
      {y : Fin n → ℝ | (∀ j, y j ≤ M) ∧ n * (I - ε) < ∑ j, φ (y j)} := by
    ext y
    simp [A1, A2, not_exists, not_lt]
  have hmain := ofReal_mul_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo hβ (a := n * (I - ε))
    (E := {y : Fin n → ℝ | (∀ j, y j ≤ M) ∧ n * (I - ε) < ∑ j, φ (y j)})
    (by linarith) hMx hδ (hcompl ▸ ((hA1m n).union (hA2m n)).compl)
    (fun y hy ↦ hy.1) fun y hy ↦ hy.2.le.trans (Finset.sum_le_sum fun j _ ↦ hφle _ (hy.1 j))
  have hn' : (1 / 2 : ℝ≥0∞) ≤ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y : Fin n → ℝ | (∀ j, y j ≤ M) ∧ n * (I - ε) < ∑ j, φ (y j)} := by
    rw [← hcompl]
    exact hn
  set q := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
    betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)
  have hq : 0 < q := div_pos hZ' hZ0
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hn' bot_le).trans hmain)
  have hexp : exp (r n / (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) =
      q * δ * exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) * exp (β * (n * (I - ε) - 1 / 2)) *
        (1 / 2) := by
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hlin : r n / (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = log q + log δ + log (1 / 2) +
        (-(β * (n + 1) / 4) * (x + δ) ^ 2) + β * (n * (I - ε) - 1 / 2) := by
      simp only [r, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
        div_inv_eq_mul]
      change (log q / (n + 1) + _ + _ - _) * _ = _
      generalize log q = L
      field_simp
      ring
    rw [hlin, exp_add, exp_add, exp_add, exp_add, exp_log hq, exp_log hδ, exp_log (by norm_num)]
    ring
  rw [hexp, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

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

/-- **The local lower bound of the large deviations of the largest particle** (Anderson, Guionnet
and Zeitouni, Theorem 2.6.6, lower bound). Let `β > 0`, and assume the two facts that are known so
far only for particular `β`: the normalized ratio `N⁻¹ log (Z'ₙ / Z_N)` of the partition function of
the `n`-particle gas with potential `((n + 1) / n) s² / 2` to that of the `N = n + 1`-particle
Gaussian gas tends to `β / 2` (their Lemma 2.6.7), and the largest particle of the `n`-particle
Gaussian gas exceeds any `M > 2` with probability tending to `0`. Then for every `x` and every
neighbourhood `U` of `x`, the largest of the `N` particles lies in `U` with probability at least
`exp (-N J_β(x) + o(N))`, where `J_β = TauCeti.Probability.gaussianLargestEigenvalueRate β`. This is
the lower-bound hypothesis `hlower` of `TauCeti.Probability.hasWeakLDP_of_forall_nhds`. -/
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
  have := isProbabilityMeasure_betaGasMeasure_sq_div_two hβ
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hU
  rw [Real.ball_eq_Ioo] at hball
  have hmap (n : ℕ) {S : Set (Fin (n + 1) → ℝ)} (hS : ∀ y ∈ S, ⨆ i, y i ∈ U) :
      betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2) S ≤
        (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i) U :=
    (measure_mono fun y hy ↦ hS y hy).trans
      (Measure.le_map_apply (Measurable.iSup measurable_pi_apply).aemeasurable U)
  rcases lt_trichotomy x 2 with hx | rfl | hx
  · simp [gaussianLargestEigenvalueRate_of_lt hx]
  · -- At the edge the rate vanishes, and the largest particle tends to `2` in probability.
    rw [gaussianLargestEigenvalueRate_two, EReal.coe_ennreal_zero, neg_zero]
    obtain ⟨c, hc, hlow⟩ := exists_eventually_betaGasMeasure_forall_le_le (V := fun s ↦ s ^ 2 / 2)
      (β := β) (by fun_prop) tendsto_logarithmicConfinement_sq_div_two
      (integrable_exp_neg_mul_sq_div_two hβ) (x := 2 - η) fun μ hμ ↦
        pos_apply_Ioi_of_isMinOn_logarithmicEnergy_sq_div_two (by linarith) μ hμ
    have hA : Tendsto (fun n ↦ betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
        {y | ∀ i, y i ≤ 2 - η}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_ofReal_exp_neg_mul_sq hc) (.of_forall fun _ ↦ bot_le) hlow
    have hB := (tendsto_add_atTop_iff_nat 1).2 (hedge (2 + η / 2) (by linarith))
    have hgood := eventually_one_half_le_measure_compl
      (P := fun n ↦ betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)) hA hB
      (fun n ↦ by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i)
          measurable_const)
      fun n ↦ by
        simp only [ofPred_exists]
        exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
          (measurable_pi_apply i)
    have hr : Tendsto (fun n : ℕ ↦ log (1 / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine (le_of_eq EReal.coe_zero.symm).trans
      (TauCeti.ENNReal.le_liminf_coe_mul_log_of_ofReal_exp_div_le
        (.of_forall fun n ↦ by positivity) (hgood.mono fun n hn ↦ ?_) hr)
    have he : exp (log (1 / 2) / ((n : ℝ) + 1) / (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = 1 / 2 := by
      rw [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, div_inv_eq_mul,
        div_mul_cancel₀ _ (by positivity), exp_log (by norm_num)]
    rw [he, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    refine hn.trans (hmap n fun y hy ↦ hball ?_)
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_forall, not_le,
      not_exists] at hy
    obtain ⟨⟨i, hi⟩, hy⟩ := hy
    have hbdd : BddAbove (range y) := (finite_range y).bddAbove
    exact ⟨hi.trans_le (le_ciSup hbdd i),
      (ciSup_le fun j ↦ not_lt.1 (hy j)).trans_lt (by linarith)⟩
  · -- Above the edge: one particle in `(x, x + δ)`, the others below `M = (2 + x) / 2`.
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
      (TauCeti.ENNReal.liminf_coe_mul_log_mono (.of_forall fun n ↦ hmap n fun z hz ↦ ?_))
    obtain ⟨hz0, hzt⟩ := hz
    have hsup : ⨆ i, z i = z 0 := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (le_ciSup (finite_range z).bddAbove 0)
      refine Fin.cases le_rfl (fun j ↦ ?_) i
      exact (hzt j).trans (by linarith [hz0.1])
    rw [hsup]
    exact hball ⟨by linarith [hz0.1], by linarith [hz0.2]⟩

/-! ### The Gaussian unitary ensemble: `β = 2` -/

/-- The logarithm of the partition function of the Hermite ensemble at `β = 2` and size `k ≥ 1`:
`log Z_k = log sf(k) + (k / 2) log (2π) - (k² / 2) log k`. -/
private theorem log_hermiteBetaPartition_two {k : ℕ} (hk : k ≠ 0) :
    log (hermiteBetaPartition 2 k) =
      log k.superFactorial + k * log (2 * π) / 2 - k ^ 2 * log k / 2 := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hsf : (0 : ℝ) < k.superFactorial := by exact_mod_cast Nat.superFactorial_pos k
  rw [hermiteBetaPartition_two, log_div (by positivity) (by positivity),
    log_mul hsf.ne' (by positivity), Real.log_pow, Real.log_pow, log_sqrt (by positivity),
    log_sqrt hk0.le]
  push_cast
  ring

/-- The normalized ratio of partition functions at `β = 2` in closed form: for `n ≥ 1`,
`log (Z'ₙ / Z_N) = N - log N - log s_N - log (4π) / 2` with `N = n + 1` and `s_N` the Stirling
sequence `N! / (√(2N) (N / e)^N)`. -/
private theorem log_betaGasPartitionFunction_two_div {n : ℕ} (hn : n ≠ 0) :
    log (betaGasPartitionFunction n 2 (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) 2 (fun s ↦ s ^ 2 / 2)) =
      (n + 1) - log (n + 1) - log (Stirling.stirlingSeq (n + 1)) - log (4 * π) / 2 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hZn := hermiteBetaPartition_pos two_pos n
  have hZn1 := hermiteBetaPartition_pos two_pos (n + 1)
  have hst := Stirling.log_stirlingSeq_formula (n + 1)
  have hexp : ((n : ℝ) + 2 * (n.choose 2 : ℕ)) / 2 = n ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    ring
  rw [betaGasPartitionFunction_const_mul_sq_div_two, betaGasPartitionFunction_quadratic_eq_hermite,
    betaGasPartitionFunction_quadratic_eq_hermite, hexp,
    log_div (by positivity) hZn1.ne', log_mul (by positivity) hZn.ne', log_rpow (by positivity),
    log_div hn0.ne' (by positivity), log_hermiteBetaPartition_two hn,
    log_hermiteBetaPartition_two (Nat.succ_ne_zero n), Nat.superFactorial_succ, Nat.cast_mul,
    log_mul (x := ((n + 1).factorial : ℝ)) (y := (n.superFactorial : ℝ)) (by positivity)
      (by exact_mod_cast (Nat.superFactorial_pos n).ne')]
  rw [Nat.cast_add_one, log_mul two_ne_zero (by positivity), log_div (by positivity)
    (exp_pos 1).ne', log_exp] at hst
  have h4 : log (4 * π) = log 2 + log (2 * π) := by
    rw [← log_mul two_ne_zero (by positivity), ← mul_assoc]
    norm_num
  rw [h4]
  push_cast
  linear_combination hst

/-- **The normalized ratio of partition functions at `β = 2`** (Anderson, Guionnet and Zeitouni,
Lemma 2.6.7, at `β = 2`). For the partition function `Z_N` of the Gaussian beta gas of `N = n + 1`
particles at `β = 2` and the partition function `Z'ₙ` of the `n`-particle gas with potential
`((n + 1) / n) s² / 2`, `N⁻¹ log (Z'ₙ / Z_N) → 1 = β / 2`. Both are explicit
(`TauCeti.Probability.hermiteBetaPartition_two`), and Stirling's formula evaluates the limit. -/
theorem tendsto_log_betaGasPartitionFunction_two_div :
    Tendsto (fun n : ℕ ↦
      log (betaGasPartitionFunction n 2 (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) 2 (fun s ↦ s ^ 2 / 2)) / (n + 1)) atTop (𝓝 1) := by
  have hN : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hs : Tendsto (fun n : ℕ ↦ log (Stirling.stirlingSeq (n + 1))) atTop (𝓝 (log √π)) :=
    ((continuousAt_log (by positivity)).tendsto).comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have hlogN : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hN
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hlogN).sub (hs.div_atTop hN)).sub
    ((tendsto_const_nhds (x := log (4 * π) / 2)).div_atTop hN)
  rw [sub_zero, sub_zero, sub_zero] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  dsimp only
  rw [log_betaGasPartitionFunction_two_div hn]
  field_simp

/-- **The largest particle of the Gaussian beta gas at `β = 1, 2` tends to the edge.** For `M > 2`,
the probability that some particle of the `n`-particle Gaussian gas at `β = 1` or `β = 2` exceeds
`M` tends to `0`. The gas is the eigenvalue law of the Gaussian orthogonal or unitary ensemble,
whose largest eigenvalue tends to `2` in probability. -/
theorem tendsto_betaGasMeasure_setOf_exists_lt {β : ℕ} (hβ : β = 1 ∨ β = 2) {M : ℝ} (hM : 2 < M) :
    Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | ∃ j, M < y j}) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have h := tendsto_measure_le_abs_eigenvalues₀_zero_gaussianEnsemble_sub_two β
    (P := fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) (G := fun _ ↦ id) (fun _ ↦ HasLaw.id)
    (sub_pos.2 hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
    fun n ↦ ?_
  have hlaw := (hasLaw_iSup_eigenvalues_gaussianEnsemble (n := n + 1) hβ
    (HasLaw.id (μ := Measure.pi fun _ : Fin (n + 1) × Fin (n + 1) ↦ gaussianReal 0 1))).map_eq
  have hset : {y : Fin (n + 1) → ℝ | ∃ j, M < y j} = (fun y ↦ ⨆ i, y i) ⁻¹' Ioi M := by
    ext y
    simp [lt_ciSup_iff (finite_range y).bddAbove]
  rw [hset, ← Measure.map_apply (.iSup measurable_pi_apply) measurableSet_Ioi, ← hlaw,
    Measure.map_apply measurable_iSup_eigenvalues_gaussianEnsemble measurableSet_Ioi]
  refine measure_mono fun g hg ↦ ?_
  simp only [mem_preimage, mem_Ioi] at hg
  simp only [mem_ofPred_eq, id]
  set hA := isHermitian_gaussianEnsemble β (n + 1) g
  have hle : ⨆ i, hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    ciSup_le fun i ↦ hA.eigenvalues₀_antitone (Fin.le_def.2 (Nat.zero_le _))
  exact (by linarith : M - 2 ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - 2).trans (le_abs_self _)

/-- **The local lower bound of the large deviations of the largest particle at `β = 2`**
(Anderson, Guionnet and Zeitouni, Theorem 2.6.6, lower bound). For the Gaussian beta gas of
`N = n + 1` particles at `β = 2`, every `x` and every neighbourhood `U` of `x`, the largest particle
lies in `U` with probability at least `exp (-N J₂(x) + o(N))`, where
`J₂ = TauCeti.Probability.gaussianLargestEigenvalueRate 2`. -/
theorem le_liminf_log_map_iSup_betaGasMeasure_two_of_mem_nhds {x : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 x) :
    -(gaussianLargestEigenvalueRate 2 x : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) 2 fun s ↦ s ^ 2 / 2).map (fun y ↦ ⨆ i, y i) U))
        atTop :=
  le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds two_pos
    (by simpa using tendsto_log_betaGasPartitionFunction_two_div)
    (fun _ hM ↦ by simpa using tendsto_betaGasMeasure_setOf_exists_lt (β := 2) (Or.inr rfl) hM) hU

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
  refine (le_liminf_log_map_iSup_betaGasMeasure_two_of_mem_nhds hU).trans_eq
    (liminf_congr (.of_forall fun n ↦ ?_))
  rw [(hasLaw_iSup_eigenvalues_gaussianEnsemble (Or.inr rfl) (hG n)).map_eq, Nat.cast_ofNat]

end TauCeti.Probability
