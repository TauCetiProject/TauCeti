/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.UpperBound
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Probability.Distributions.BetaGas.OneParticle
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.EdgeLimit

/-!
# The large deviation principle for the largest eigenvalue of the Gaussian ensembles

For `β > 0`, the largest of the `N = n + 1` particles of the Gaussian beta gas, with weight
`exp (-(β N / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ|^β`, satisfies the large deviation principle at speed `N`
with the good rate function `J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt` for `x ≥ 2` and `+∞` for `x < 2`
(Anderson–Guionnet–Zeitouni, Theorem 2.6.6), provided the normalized logarithm
`N⁻¹ log (Z'ₙ / Z_N)` of the ratio of partition functions tends to `β / 2` (their Lemma 2.6.7) and
the largest particle is exponentially tight at speed `N`. The ratio limit holds whenever the largest
particle tends to the edge `2` in probability
(`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`).

This file first proves the local lower bound of that principle: for every `x` and every
neighbourhood `U` of `x`, `liminf N⁻¹ log P(max_i xᵢ ∈ U) ≥ -J_β(x)`. For `x > 2`, let one
particle lie in `(x, x + δ)` and the others below `(2 + x) / 2`. The asymptotic lower bound for one
particle above the bulk
(`TauCeti.Probability.le_liminf_log_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo`), with the
limit of `N⁻¹ log (Z'ₙ / Z_N)`
(`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`), gives the rate
`-J_β(x)` as `δ ↓ 0`. At the edge `x = 2` the bound follows from the bounds at the points `y > 2`
near `2`, as `J_β` is continuous on `[2, ∞)`. The ratio limit uses the bound for one particle near
the bulk as well as the one above it, so the local lower bound is proved here, after that limit,
rather than with the bound above the bulk. The local upper bound
`TauCeti.Probability.iInf_limsup_log_map_iSup_betaGasMeasure_sq_div_two_le` and exponential
tightness bound the probability that the largest particle exceeds `M > 2` by
`exp (-N J_β(M) + o(N))`, which gives the edge limit that the local lower bound needs. The weak
principle is assembled from the two local bounds; exponential tightness upgrades it to the full
principle (`TauCeti.Probability.HasWeakLDP.hasLDP`).

For `β = 1` (GOE) and `β = 2` (GUE) the largest particle of the gas has the law of the largest
eigenvalue of `TauCeti.Probability.gaussianEnsemble β N` built from independent standard Gaussian
coordinates (`TauCeti.Probability.hasLaw_iSup_eigenvalues_gaussianEnsemble`). The indexed
eigenvalue vector is not exchangeable, so the comparison with the gas is through
permutation-invariant statistics such as the largest eigenvalue. Both inputs are then theorems:
the largest eigenvalue tends to `2` in probability
(`TauCeti.Probability.tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt`), and it is exponentially
tight at speed `N` by the sub-Gaussian bound on the operator norm
(`TauCeti.Probability.isExponentiallyTight_map_iSup_eigenvalues_gaussianEnsemble`), applied on the
product spaces of the Gaussian coordinates. This gives the principle for the largest particle of
the gas at `β = 1, 2`, and so the largest-eigenvalue large deviation principle of the GOE and GUE.
It is not derived from the empirical-measure principle at speed `N²` by contraction. As the rate
vanishes only at `2`, the probability that the largest eigenvalue leaves a neighbourhood of `2` is
eventually at most `exp (-c N)`, which is summable, so by the Borel–Cantelli lemma it tends to `2`
almost surely, whatever the coupling of the arrays across `N`.

## Main results

* `TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds`: the local
  lower bound of the large deviations of the largest particle, for every `β > 0`, given the edge
  limit.
* `TauCeti.Probability.hasLDP_map_iSup_betaGasMeasure_sq_div_two`: the principle for the largest
  particle of the Gaussian beta gas, for every `β > 0`, given the limit of the ratio of partition
  functions and exponential tightness.
* `TauCeti.Probability.hasLDP_map_iSup_betaGasMeasure_sq_div_two_of_eq_one_or_two`: the principle
  for the largest particle of the Gaussian beta gas at `β = 1, 2`, with no hypotheses.
* `TauCeti.Probability.hasLDP_map_iSup_eigenvalues_gaussianEnsemble`: the principle for the
  largest eigenvalue of the GOE and GUE.
* `TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble`: the largest eigenvalue of
  the GOE and GUE tends to `2` almost surely, for any coupling of the arrays across `N`.
* `TauCeti.Probability.ae_tendsto_iInf_eigenvalues_gaussianEnsemble`: likewise the smallest
  eigenvalue tends to `-2`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.2, Theorem 2.6.6 and Lemma 2.6.7.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### The local lower bound -/

section LowerBound

variable {β : ℝ}

/-- **The local lower bound above the edge.** For `x > 2`, under the edge input of
`TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds`, let one particle
lie in `(x, x + δ)` and the others below `M = (2 + x) / 2`, and let `δ` and `ε` tend to `0` in the
bound for one particle above the bulk. -/
private theorem le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_two_lt (hβ : 0 < β)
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
  have hJ : -(β / 4 * x ^ 2 - β / 2 - β * I) = β / 2 - β / 4 * x ^ 2 + β * I := by ring
  rw [← EReal.coe_ennreal_toReal (x := gaussianLargestEigenvalueRate β x) (by simp [hx.not_gt]),
    ← EReal.coe_neg, toReal_gaussianLargestEigenvalueRate_eq_integral_log hβ.le hx.le, hJ]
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
  have hδη : δ k ≤ η / 2 :=
    mul_le_of_le_one_right (by positivity)
      (div_le_one_of_le₀ (le_add_of_nonneg_left k.cast_nonneg) (by positivity))
  refine (le_liminf_log_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo hβ
    (tendsto_log_betaGasPartitionFunction_sq_div_two_div hβ hedge) (M := (2 + x) / 2)
    (by linarith) (by linarith) (hedge _ (by linarith)) hδk (by positivity)).trans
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
and Zeitouni, Theorem 2.6.6, lower bound). Let `β > 0`, and assume that the largest particle of the
`n`-particle Gaussian beta gas exceeds any `M > 2` with probability tending to `0`. Then for every
`x` and every neighbourhood `U` of `x`, the largest of the `N = n + 1` particles lies in `U` with
probability at least `exp (-N J_β(x) + o(N))`, where
`J_β = TauCeti.Probability.gaussianLargestEigenvalueRate β`. The limit of the ratio of partition
functions (their Lemma 2.6.7) that the proof uses is derived from the same input, by
`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`. This is the lower-bound
hypothesis `hlower` of `TauCeti.Probability.hasWeakLDP_of_forall_nhds`. -/
theorem le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds (hβ : 0 < β)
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
    exact le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_two_lt hβ hedge hy
      (mem_interior_iff_mem_nhds.1 hyU)
  · exact le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_two_lt hβ hedge hx hU

end LowerBound

/-! ### The principle -/

section Principle

variable {β : ℝ}

/-- The edge limit from the upper bound. If the normalized ratio of partition functions tends to
`β / 2` and the largest particle is exponentially tight at speed `N`, then for `M > 2` some particle
exceeds `M` with probability tending to `0`: the largest particle lies in `[M, ∞)` with probability
at most `exp (-N J_β(M) + o(N))`, and `J_β(M) > 0`. -/
private theorem tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt_of_tendsto (hβ : 0 < β)
    (hZ : Tendsto (fun n : ℕ ↦
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1)) atTop (𝓝 (β / 2)))
    (ht : IsExponentiallyTight atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map fun y ↦ ⨆ i, y i))
    {M : ℝ} (hM : 2 < M) :
    Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | ∃ j, M < y j}) atTop (𝓝 0) := by
  have hε : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have hlim := ht.limsup_coe_mul_log_le_biSup_of_isClosed hε (isClosed_Ici (a := M))
    fun x _ ↦ iInf_limsup_log_map_iSup_betaGasMeasure_sq_div_two_le hβ hZ ht x
  -- `J_β` is positive at `M` and nondecreasing on `[M, ∞)`.
  have hJ : 0 < gaussianLargestEigenvalueRate β M :=
    pos_iff_ne_zero.2 fun h ↦ hM.ne' ((gaussianLargestEigenvalueRate_eq_zero_iff hβ).1 h)
  have hneg : ⨆ x ∈ Ici M, -(gaussianLargestEigenvalueRate β x : EReal) < 0 := by
    refine (iSup₂_le fun x (hx : M ≤ x) ↦ EReal.neg_le_neg_iff.2
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 (monotoneOn_gaussianLargestEigenvalueRate β hM.le
        (hM.le.trans hx) hx))).trans_lt ?_
    exact EReal.neg_lt_zero.2 (EReal.coe_ennreal_pos.2 hJ)
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (TauCeti.ENNReal.tendsto_zero_of_limsup_coe_mul_log_lt_zero hε
      (hlim.trans_lt hneg)) (fun _ ↦ bot_le) fun n ↦ ?_)
  rw [Measure.map_apply (.iSup measurable_pi_apply) measurableSet_Ici]
  exact measure_mono fun y ⟨j, hj⟩ ↦ hj.le.trans (le_ciSup (finite_range y).bddAbove j)

/-- **The large deviation principle for the largest particle of the Gaussian beta gas**
(Anderson, Guionnet and Zeitouni, Theorem 2.6.6). Let `β > 0`, and assume that the normalized
ratio `N⁻¹ log (Z'ₙ / Z_N)` of partition functions tends to `β / 2` (their Lemma 2.6.7), and that
the laws of the largest of `N = n + 1` particles are exponentially tight at speed `N`. Here `Z_N`
is the partition function of the `N`-particle Gaussian gas and `Z'ₙ` that of the `n`-particle gas
with potential `((n + 1) / n) s² / 2`. Then these laws satisfy the large deviation principle at
inverse speed `N⁻¹` with the good rate function
`J_β = TauCeti.Probability.gaussianLargestEigenvalueRate β`. The ratio limit follows from the
convergence in probability of the largest particle to the edge `2`, by
`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`. -/
theorem hasLDP_map_iSup_betaGasMeasure_sq_div_two (hβ : 0 < β)
    (hZ : Tendsto (fun n : ℕ ↦
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1)) atTop (𝓝 (β / 2)))
    (ht : IsExponentiallyTight atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map fun y ↦ ⨆ i, y i)) :
    HasLDP atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map fun y ↦ ⨆ i, y i)
      (gaussianLargestEigenvalueRate β) := by
  have hε : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  refine (hasWeakLDP_of_forall_nhds
    (iInf_limsup_log_map_iSup_betaGasMeasure_sq_div_two_le hβ hZ ht)
    (fun x U hU ↦ le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds hβ
      (fun M hM ↦ tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt_of_tendsto hβ hZ ht hM) hU)
    (lowerSemicontinuous_gaussianLargestEigenvalueRate β) hε
    (.of_forall fun n ↦ by positivity)).hasLDP ht hε

end Principle

/-- **The large deviation principle for the largest particle of the Gaussian beta gas at
`β = 1, 2`** (Anderson, Guionnet and Zeitouni, Theorem 2.6.6). For `β = 1` and `β = 2`, the laws of
the largest of the `N = n + 1` particles of the Gaussian beta gas satisfy the large deviation
principle at inverse speed `N⁻¹` with the good rate function `J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt`
for `x ≥ 2` and `+∞` for `x < 2` (`TauCeti.Probability.gaussianLargestEigenvalueRate β`). The
largest particle of the gas has the law of the largest eigenvalue of the GOE or GUE built from the
coordinates of the product of standard Gaussian laws, which tends to the edge `2` and is
exponentially tight. -/
theorem hasLDP_map_iSup_betaGasMeasure_sq_div_two_of_eq_one_or_two {β : ℕ}
    (hβ : β = 1 ∨ β = 2) :
    HasLDP atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2).map fun y ↦ ⨆ i, y i)
      (gaussianLargestEigenvalueRate β) := by
  have hβ' : (0 : ℝ) < β := by rcases hβ with rfl | rfl <;> norm_num
  have hG (n : ℕ) : HasLaw (id : (Fin (n + 1) × Fin (n + 1) → ℝ) → _)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (Measure.pi fun _ ↦ gaussianReal 0 1) := HasLaw.id
  have hlaw (n : ℕ) := (hasLaw_iSup_eigenvalues_gaussianEnsemble hβ (hG n)).map_eq
  have ht := isExponentiallyTight_map_iSup_eigenvalues_gaussianEnsemble (β := β) (K := 1)
    (fun n ↦ (hasLaw_pi_iff.1 (hG n)).1) fun n p ↦ by
      simpa using ((hasLaw_pi_iff.1 (hG n)).2 p).hasSubgaussianMGF
  simp only [hlaw] at ht
  exact hasLDP_map_iSup_betaGasMeasure_sq_div_two hβ'
    (tendsto_log_betaGasPartitionFunction_sq_div_two_div hβ'
      fun M hM ↦ tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt hβ hM) ht

/-- **The large deviation principle for the largest eigenvalue of the GOE and GUE** (Anderson,
Guionnet and Zeitouni, Theorem 2.6.6). Let `G n` be arrays with independent standard Gaussian
coordinates, each on its own probability space `(Ω n, P n)`, and let `λ_max` be the largest
eigenvalue of `gaussianEnsemble β N (G n)`, `N = n + 1`, which is the Gaussian orthogonal ensemble
for `β = 1` and the Gaussian unitary ensemble for `β = 2`. The laws of `λ_max` satisfy the large
deviation principle at inverse speed `N⁻¹` with the good rate function
`J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt` for `x ≥ 2` and `+∞` for `x < 2`
(`TauCeti.Probability.gaussianLargestEigenvalueRate β`). -/
theorem hasLDP_map_iSup_eigenvalues_gaussianEnsemble {β : ℕ} (hβ : β = 1 ∨ β = 2) {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) :
    HasLDP atTop (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹)
      (fun n ↦ (P n).map fun ω ↦
        ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i)
      (gaussianLargestEigenvalueRate β) := by
  have hlaw (n : ℕ) := (hasLaw_iSup_eigenvalues_gaussianEnsemble hβ (hG n)).map_eq
  simp only [hlaw]
  exact hasLDP_map_iSup_betaGasMeasure_sq_div_two_of_eq_one_or_two hβ

/-- **The largest eigenvalue of the GOE and GUE tends to `2` almost surely.** Let each array `G n`
have independent standard Gaussian coordinates. Then almost surely the largest eigenvalue of
`gaussianEnsemble β N (G n)`, `N = n + 1`, tends to `2`. No relation between the arrays for
different `n` is assumed. -/
theorem ae_tendsto_iSup_eigenvalues_gaussianEnsemble {β : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      ⨆ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) atTop (𝓝 2) := by
  -- For `β ≠ 1` the matrix `gaussianEnsemble β` is the GUE matrix `gaussianEnsemble 2`.
  wlog hβ : β = 1 ∨ β = 2 generalizing β
  · simpa only [gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one (not_or.1 hβ).1]
      using this (.inr rfl)
  have hβ' : (0 : ℝ) < β := by rcases hβ with rfl | rfl <;> norm_num
  -- By the large deviation principle at speed `N`, whose rate vanishes only at `2`, the probability
  -- of leaving a neighbourhood of `2` is eventually at most `exp (-c N)`, which is summable.
  refine (hasLDP_map_iSup_eigenvalues_gaussianEnsemble (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) hβ
    hG).ae_tendsto_of_hasLaw (isGoodRateFunction_gaussianLargestEigenvalueRate hβ')
    (fun x hx ↦ (gaussianLargestEigenvalueRate_eq_zero_iff hβ').1 hx) (fun c hc ↦ ?_)
    fun n ↦ ⟨measurable_iSup_eigenvalues_gaussianEnsemble.comp_aemeasurable (hG n).aemeasurable,
      rfl⟩
  push_cast
  simp only [div_inv_eq_mul]
  exact Real.summable_exp_nat_mul_of_ge (f := fun n ↦ (n : ℝ) + 1) (neg_neg_of_pos hc)
    fun n ↦ by linarith

/-- **The smallest eigenvalue of the GOE and GUE tends to `-2` almost surely.** It is the negative
of the largest eigenvalue for the array `-G n`, which has the same law as `G n`, so its limit is the
negative of the limit `2` of the largest eigenvalue. No relation between the arrays for different
`n` is assumed. -/
theorem ae_tendsto_iInf_eigenvalues_gaussianEnsemble {β : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      ⨅ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) atTop (𝓝 (-2)) := by
  have hlaw (n : ℕ) : HasLaw (-G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P :=
    (HasLaw.mk (by fun_prop) (Measure.map_neg_eq_self _)).comp (hG n)
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hlaw] with ω hω
  refine hω.neg.congr fun n ↦ ?_
  have hH := isHermitian_gaussianEnsemble β (n + 1) (G n ω)
  rw [(isHermitian_gaussianEnsemble β (n + 1) _).iSup_eigenvalues_eq_eigenvalues₀,
    hH.iInf_eigenvalues_eq_eigenvalues₀,
    Matrix.IsHermitian.eigenvalues₀_congr (gaussianEnsemble_neg (G n ω)) _ hH.neg,
    hH.eigenvalues₀_neg, neg_neg]
  congr 1

end TauCeti.Probability
