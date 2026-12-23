/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.Normalized
public import Mathlib.Probability.HasLaw
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.LargeDeviations.RateFunction
import TauCeti.Topology.Instances.EReal.Affine

/-!
# The large deviation principle for beta-gas empirical measures

For a continuous potential `V` whose confinement term `V(x) / 2 - log (1 + |x|)` tends to infinity,
and `exp (-(β / 2) V)` integrable, the empirical measure `L_N` of the beta gas of `N` particles
satisfies the large deviation principle at speed `N²` with the good rate function
`(β / 2) (E_V(μ) - min E_V)` (Anderson–Guionnet–Zeitouni, Theorem 2.6.1, whose rate is this one in
the present normalization).

The closed-set upper bound of the unnormalized gas
(`TauCeti.Probability.limsup_betaGasWeight_le_of_isClosed`) and its open-set lower bound
(`TauCeti.Probability.le_liminf_betaGasWeight_of_isOpen`), applied to the whole space, give the
free energy `N⁻² log Z_N → -(β / 2) min E_V`
(`TauCeti.Probability.tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction`). Dividing by `Z_N`
therefore shifts both bounds by the same constant `(β / 2) min E_V`
(`TauCeti.Probability.limsup_betaGasMeasure_le_of_isClosed` and
`TauCeti.Probability.le_liminf_betaGasMeasure_of_le_liminf_betaGasWeight`), which turns them into
the two halves of the principle for the beta-gas probability measures. The rate is good
(`TauCeti.Probability.isGoodRateFunction_ofReal_mul_logarithmicEnergyRate`), and its affine form
(`TauCeti.Probability.neg_coe_ofReal_mul_logarithmicEnergyRate`) matches the shifted bounds.

For the quadratic potential `x ^ 2 / 2` the minimum energy is `3 / 4`, attained by the standard
semicircle law, so the rate is `(β / 2) (E_V(μ) - 3 / 4)`.

The principle also controls the left tail of the largest particle (Anderson–Guionnet–Zeitouni,
§2.6.2). If every minimizer charges `(x, ∞)`, then the configurations with all particles in
`(-∞, x]` have empirical measures outside the weakly open set of measures charging `(x, ∞)`, so
their probability is at most `exp (-c N²)`. Conversely, Gibbs' lower bound on these
configurations (`TauCeti.Probability.le_liminf_setLIntegral_betaGasWeight`), at a measure with a
bounded density carried by `(-∞, x]`, bounds the probability below on the same scale `N²`. In
particular, at the speed `N` of large deviations of the largest particle this left tail is
negligible.

Throughout, `N = n + 1` particles are indexed by `n : ℕ` and the inverse speed is `(n + 1)⁻²`.

## Main results

* `TauCeti.Probability.hasLDP_betaGasMeasure`: the large deviation principle.
* `TauCeti.Probability.hasLDP_betaGasMeasure_sq_div_two`: the principle for the Gaussian
  potential, with rate `(β / 2) (E_V(μ) - 3 / 4)`.
* `TauCeti.Probability.exists_eventually_betaGasMeasure_compl_le`: the empirical measure leaves
  every weakly open set containing the energy minimizers with probability at most
  `exp (-c N²)`, without a free-energy hypothesis.
* `TauCeti.Probability.exists_eventually_betaGasMeasure_forall_le_le`: if every minimizer of the
  energy charges `(x, ∞)`, all particles lie in `(-∞, x]` with probability at most `exp (-c N²)`.
* `TauCeti.Probability.le_liminf_betaGasMeasure_forall_le`: conversely, this probability is at
  least `exp (-(β / 2) N² (E_V(μ) - min E_V) + o(N²))` for every measure `μ` with a bounded
  density, not charging `(x, ∞)`, that integrates `V`.
* `TauCeti.Probability.tendsto_log_map_iSup_betaGasMeasure_Iic`: at speed `N` the normalized
  logarithms of these probabilities tend to `-∞`.
* `TauCeti.Probability.ae_tendsto_of_hasLaw_map_empiricalMeasureOfFintype`: if the energy has a
  unique minimizer, random probability measures on one probability space with the laws of the
  beta-gas empirical measures of `N = 1, 2, …` particles converge almost surely to it, whatever
  their joint law.
* `TauCeti.Probability.ae_tendsto_empiricalMeasureOfFintype_of_hasLaw`: in particular the empirical
  measures of beta-gas configurations of `N = 1, 2, …` particles on one probability space converge
  almost surely to it.
* `TauCeti.Probability.ae_tendsto_empiricalMeasureOfFintype_of_hasLaw_sq_div_two`: for the
  Gaussian potential they converge almost surely to the standard semicircle law.
* `TauCeti.Probability.exists_eventually_betaGasMeasure_setOf_sum_le_le` and
  `TauCeti.Probability.tendsto_betaGasMeasure_setOf_sum_le`: the linear statistic `∑ⱼ φ (yⱼ)` of a
  bounded continuous `φ` falls below `n a`, for any `a` below `∫ φ dμ` at every minimizer `μ` of
  the energy, with probability at most `exp (-c n²)`, which tends to `0`.
* `TauCeti.Probability.tendsto_betaGasMeasure_sq_div_two_setOf_sum_le`: for the Gaussian potential
  this holds for every `a < ∫ φ dσ`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.1, Theorem 2.6.1 and its proof, pp. 73–79.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ}

/-- On every set of probability measures, the affine image `-(β / 2) inf E_V + (β / 2) m` of the
energy infimum is at most the negated infimum of the rate `(β / 2) (E_V - m)`, where `m` is the
finite infimum of the energy over all probability measures: the shift is antitone and continuous,
so it maps the infimum to a supremum. -/
private theorem coe_neg_mul_biInf_logarithmicEnergy_add_le (hβ : 0 < β) {m : ℝ}
    (hm : ⨅ ν, logarithmicEnergy V ν = m) (S : Set (ProbabilityMeasure ℝ)) :
    ((-(β / 2) : ℝ) : EReal) * (⨅ μ ∈ S, logarithmicEnergy V μ) + ((β / 2 * m : ℝ) : EReal) ≤
      -((⨅ μ ∈ S, ENNReal.ofReal (β / 2) * logarithmicEnergyRate V μ : ℝ≥0∞) : EReal) := by
  rw [iInf_subtype', EReal.coe_mul_iInf_add_coe_of_neg (by linarith : -(β / 2) < 0)]
  refine iSup_le fun μ ↦ ?_
  rw [← neg_coe_ofReal_mul_logarithmicEnergyRate hβ.le hm, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact biInf_le _ μ.property

/-- **Large deviation principle for beta-gas empirical measures.** Let `V` be a continuous
potential whose confinement term `V(x) / 2 - log (1 + |x|)` tends to infinity, with
`exp (-(β / 2) V)` integrable. Then the laws of the empirical measures of the beta gas of
`N = n + 1` particles satisfy the large deviation principle on the probability measures, at inverse
speed `N⁻²`, with rate `(β / 2) (E_V(μ) - min E_V)` (Anderson–Guionnet–Zeitouni, Theorem 2.6.1). -/
theorem hasLDP_betaGasMeasure (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0) ^ 2)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype)
      (fun μ ↦ ENNReal.ofReal (β / 2) * logarithmicEnergyRate V μ) := by
  obtain ⟨a, ha⟩ := exists_le_logarithmicEnergyKernel hV.lowerSemicontinuous hconf
  have hβ := pos_of_integrable_of_le_logarithmicEnergyKernel ha hint
  -- The minimum energy is a real number `m`.
  obtain ⟨μ₀, -, hfin⟩ := exists_isMinOn_logarithmicEnergy hV.lowerSemicontinuous hconf
  set m := (⨅ ν, logarithmicEnergy V ν).toReal
  have hm : ⨅ ν, logarithmicEnergy V ν = m := (coe_toReal_iInf_logarithmicEnergy hfin).symm
  -- The scaled free energies converge to `-(β / 2) m`.
  have hz := tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction hV hconf hint
  rw [hm, ← EReal.coe_mul] at hz
  refine ⟨(isGoodRateFunction_ofReal_mul_logarithmicEnergyRate hβ hV.lowerSemicontinuous
    hconf).lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · -- Lower bound: at each point of `G`, shift the local lower bound of the unnormalized gas.
    refine TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun μ hμ ↦ ?_
    rw [neg_coe_ofReal_mul_logarithmicEnergyRate hβ.le hm]
    exact le_liminf_betaGasMeasure_of_le_liminf_betaGasWeight hz.limsup_eq.le
      (.of_forall fun n ↦ integrable_betaGasWeight_of_tendsto_logarithmicConfinement
        hV.lowerSemicontinuous hconf hint (n + 1))
      (le_liminf_betaGasWeight_of_mem_nhds_of_continuous hV ha (hG.mem_nhds hμ))
  · -- Upper bound: shift the closed-set bound of the normalized gas.
    exact (limsup_betaGasMeasure_le_of_isClosed hV.lowerSemicontinuous hconf hint
      hz.liminf_eq.ge hF).trans (coe_neg_mul_biInf_logarithmicEnergy_add_le hβ hm F)

/-- **Large deviation principle for the Gaussian beta gas.** For the quadratic potential
`V x = x ^ 2 / 2` and `0 < β`, the laws of the empirical measures of the beta gas of `N = n + 1`
particles satisfy the large deviation principle at inverse speed `N⁻²` with rate
`(β / 2) (E_V(μ) - 3 / 4)`, which vanishes only at the standard semicircle law. -/
theorem hasLDP_betaGasMeasure_sq_div_two (hβ : 0 < β) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0) ^ 2)⁻¹)
      (fun n ↦ (betaGasMeasure (n + 1) β fun x ↦ x ^ 2 / 2).map empiricalMeasureOfFintype)
      (fun μ ↦ ENNReal.ofReal (β / 2) *
        (logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ - ((3 / 4 : ℝ) : EReal)).toENNReal) := by
  simpa only [logarithmicEnergyRate_def, iInf_logarithmicEnergy_sq_div_two] using
    hasLDP_betaGasMeasure (by fun_prop) tendsto_logarithmicConfinement_sq_div_two
      (integrable_exp_neg_mul_sq_div_two hβ)

/-- **Exponential concentration on the equilibrium measures.** For a continuous potential `V`
whose confinement term tends to infinity, with `exp (-(β / 2) V)` integrable, and a weakly open
set `U` of probability measures containing every minimizer of the energy, there is `c > 0` such
that the empirical measure of the beta gas of `N = n + 1` particles lies outside `U` with
probability eventually at most `exp (-c N²)`. -/
theorem exists_eventually_betaGasMeasure_compl_le (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {U : Set (ProbabilityMeasure ℝ)}
    (hU : IsOpen U) (hmin : ∀ μ, IsMinOn (logarithmicEnergy V) univ μ → μ ∈ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype Uᶜ ≤
        ENNReal.ofReal (exp (-c * ((n + 1 : ℝ) ^ 2))) := by
  have hβ := pos_of_integrable_of_tendsto_logarithmicConfinement hconf hint
  obtain ⟨c, hc, h⟩ := (hasLDP_betaGasMeasure hV hconf hint).exists_eventually_measure_compl_le
    (isGoodRateFunction_ofReal_mul_logarithmicEnergyRate hβ hV.lowerSemicontinuous hconf) hU
    fun μ h0 ↦ hmin μ (logarithmicEnergyRate_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left
      (ENNReal.ofReal_pos.2 (half_pos hβ)).ne'))
  refine ⟨c, hc, h.mono fun n hn ↦ hn.trans_eq ?_⟩
  push_cast
  rw [div_inv_eq_mul, neg_mul]

/-- **The left tail of the largest particle at speed `N²`.** For a continuous potential `V` whose
confinement term tends to infinity, with `exp (-(β / 2) V)` integrable, and a point `x` such that
every minimizer of the energy charges `(x, ∞)`, there is `c > 0` such that all `N = n + 1`
particles of the beta gas lie in `(-∞, x]` with probability eventually at most `exp (-c N²)`. Their
empirical measure then does not charge the open set `(x, ∞)`, while the probability measures that
charge it form a weakly open set containing every minimizer. -/
theorem exists_eventually_betaGasMeasure_forall_le_le (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {x : ℝ}
    (hx : ∀ μ : ProbabilityMeasure ℝ, IsMinOn (logarithmicEnergy V) univ μ →
      0 < (μ : Measure ℝ) (Ioi x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      betaGasMeasure (n + 1) β V {y | ∀ i, y i ≤ x} ≤
        ENNReal.ofReal (exp (-c * ((n + 1 : ℝ) ^ 2))) := by
  obtain ⟨c, hc, h⟩ := exists_eventually_betaGasMeasure_compl_le hV hconf hint
    ((ProbabilityMeasure.lowerSemicontinuous_apply_of_isOpen isOpen_Ioi).isOpen_preimage 0) hx
  refine ⟨c, hc, h.mono fun n hn ↦ le_trans ?_ hn⟩
  refine le_trans (measure_mono fun y hy ↦ ?_)
    (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable _)
  simp only [mem_preimage, mem_compl_iff, mem_Ioi, empiricalMeasureOfFintype_pos_iff, not_exists,
    not_lt]
  exact hy

/-- **The left tail of the largest particle at speed `N²`: the lower bound.** For a continuous
potential `V` whose confinement term tends to infinity, with `exp (-(β / 2) V)` integrable, let a
probability measure `μ ≤ c • volume`, for a finite `c`, integrate `V` and not charge `(x, ∞)`.
Then all `N = n + 1` particles of the beta gas lie in `(-∞, x]` with probability at least
`exp (-(β / 2) N² (E_V(μ) - min E_V) + o(N²))`, since `N` points sampled from `μ` all lie there.
Together with `TauCeti.Probability.exists_eventually_betaGasMeasure_forall_le_le`, this places the
left tail of the largest particle on the exponential scale `N²` whenever such a `μ` has finite
energy. -/
theorem le_liminf_betaGasMeasure_forall_le (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {x : ℝ} {μ : ProbabilityMeasure ℝ}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hμ : (μ : Measure ℝ) ≤ c • volume) (hVμ : Integrable V μ)
    (hμx : (μ : Measure ℝ) (Ioi x) = 0) :
    -((ENNReal.ofReal (β / 2) * logarithmicEnergyRate V μ : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (betaGasMeasure (n + 1) β V {y | ∀ i, y i ≤ x})) atTop := by
  obtain ⟨a, ha⟩ := exists_le_logarithmicEnergyKernel hV.lowerSemicontinuous hconf
  have hβ := pos_of_integrable_of_le_logarithmicEnergyKernel ha hint
  obtain ⟨μ₀, -, hfin⟩ := exists_isMinOn_logarithmicEnergy hV.lowerSemicontinuous hconf
  set m := (⨅ ν, logarithmicEnergy V ν).toReal
  have hm : ⨅ ν, logarithmicEnergy V ν = m := (coe_toReal_iInf_logarithmicEnergy hfin).symm
  have hz := tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction hV hconf hint
  rw [hm, ← EReal.coe_mul] at hz
  -- All particles lie in `(-∞, x]` exactly when the empirical measure does not charge `(x, ∞)`.
  set U : Set (ProbabilityMeasure ℝ) :=
    (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) (Ioi x)) ⁻¹' {0}
  have hU : MeasurableSet U :=
    (Measure.measurable_coe measurableSet_Ioi).comp measurable_subtypeVal
      (measurableSet_singleton 0)
  have hpre (n : ℕ) :
      (empiricalMeasureOfFintype ⁻¹' U : Set (Fin (n + 1) → ℝ)) = {y | ∀ i, y i ≤ x} := by
    ext y
    simp only [U, mem_preimage, mem_singleton_iff]
    rw [← nonpos_iff_eq_zero, ← not_lt, empiricalMeasureOfFintype_pos_iff]
    simp
  have hA (n : ℕ) : MeasurableSet {y : Fin (n + 1) → ℝ | ∀ i, y i ≤ x} := by
    rw [← hpre n]
    exact measurable_empiricalMeasureOfFintype hU
  -- Under `μ^⊗N` every particle lies in `(-∞, x]` almost surely.
  have hIic : (μ : Measure ℝ) (Iic x) = 1 := by
    rw [← compl_Ioi, prob_compl_eq_one_iff measurableSet_Ioi]
    exact hμx
  have hA1 (n : ℕ) :
      Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure ℝ)) {y | ∀ i, y i ≤ x} = 1 := by
    have : {y : Fin (n + 1) → ℝ | ∀ i, y i ≤ x} = univ.pi fun _ ↦ Iic x :=
      ext fun y ↦ (mem_univ_pi (f := y) (t := fun _ ↦ Iic x)).symm
    rw [this, Measure.pi_pi]
    simp [hIic]
  have hL := (le_liminf_setLIntegral_betaGasWeight (β := β) hc hμ ha hVμ hA
    (tendsto_const_nhds.congr fun n ↦ (hA1 n).symm)).trans
    (ENNReal.liminf_coe_mul_log_mono (.of_forall fun n ↦
      (withDensity_apply _ (hA n)).symm.trans_le <| (measure_mono (hpre n).ge).trans
        (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable U)))
  rw [neg_coe_ofReal_mul_logarithmicEnergyRate hβ.le hm]
  refine (le_liminf_betaGasMeasure_of_le_liminf_betaGasWeight hz.limsup_eq.le
    (.of_forall fun n ↦ integrable_betaGasWeight_of_tendsto_logarithmicConfinement
      hV.lowerSemicontinuous hconf hint (n + 1)) hL).trans_eq (liminf_congr (.of_forall fun n ↦ ?_))
  rw [Measure.map_apply measurable_empiricalMeasureOfFintype hU, hpre n]

/-- **The left tail of the largest particle at speed `N`.** Under the hypotheses of
`TauCeti.Probability.exists_eventually_betaGasMeasure_forall_le_le`, the normalized logarithms
`N⁻¹ log P(max_i y_i ≤ x)` for the largest of the `N = n + 1` particles of the beta gas tend to
`-∞`: at the speed `N` of large deviations of the largest particle, this left tail is negligible,
since it decays at speed `N²`. -/
theorem tendsto_log_map_iSup_betaGasMeasure_Iic (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {x : ℝ}
    (hx : ∀ μ : ProbabilityMeasure ℝ, IsMinOn (logarithmicEnergy V) univ μ →
      0 < (μ : Measure ℝ) (Ioi x)) :
    Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log ((betaGasMeasure (n + 1) β V).map (fun y ↦ ⨆ i, y i) (Iic x))) atTop (𝓝 ⊥) := by
  obtain ⟨c, hc, h⟩ := exists_eventually_betaGasMeasure_forall_le_le hV hconf hint hx
  refine EReal.tendsto_nhds_bot_iff_real.2 fun r ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (-r / c)
  filter_upwards [h, eventually_ge_atTop N] with n hn hNn
  rw [Measure.map_apply (.iSup measurable_pi_apply) measurableSet_Iic]
  calc _ ≤ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (exp (-c * ((n + 1 : ℝ) ^ 2)))) :=
        TauCeti.ENNReal.coe_mul_log_monotone _ <| le_trans
          (measure_mono fun y hy ↦ (ciSup_le_iff (Set.finite_range _).bddAbove).1 hy) hn
    _ = ((-c * (n + 1) : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos (exp_pos _), log_exp, ← EReal.coe_mul]
        congr 1
        push_cast
        field_simp
    _ < r := by
        have hn' : -r / c < n + 1 := hN.trans_le (by exact_mod_cast hNn.trans n.le_succ)
        rw [div_lt_iff₀ hc] at hn'
        exact EReal.coe_lt_coe_iff.2 (by linarith)

/-- **Almost sure convergence to the equilibrium measure.** Let `V` be a continuous potential whose
confinement term tends to infinity, and let `μV` be the only minimizer of the energy. If, on one
probability space, the random probability measure `Y n` has the law of the empirical measure of the
beta gas of `N = n + 1` particles, then almost surely `Y n` converges weakly to `μV`, whatever the
joint law of the `Y n`. The probabilities of leaving a neighbourhood of `μV` are eventually at most
`exp (-c N²)`, which is summable, so the Borel–Cantelli lemma applies along a countable
neighbourhood basis (Anderson–Guionnet–Zeitouni, §2.6.1). No integrability of `exp (-(β / 2) V)` is
assumed: without it the one-particle gas law is zero, which forces `P = 0`. -/
theorem ae_tendsto_of_hasLaw_map_empiricalMeasureOfFintype {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) {μV : ProbabilityMeasure ℝ}
    (hmin : ∀ μ, IsMinOn (logarithmicEnergy V) univ μ → μ = μV) {Y : ℕ → Ω → ProbabilityMeasure ℝ}
    (hY : ∀ n, HasLaw (Y n) ((betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 μV) := by
  obtain rfl | hP := eq_or_ne P 0
  · simp
  -- As `P ≠ 0`, the one-particle gas law is not zero, so its weight is integrable.
  have hint : Integrable fun y ↦ exp (-(β / 2) * V y) := by
    by_contra hint
    have h1 : betaGasMeasure 1 β V = 0 := by
      rw [← Measure.map_eq_zero_iff (measurable_pi_apply 0).aemeasurable,
        betaGasMeasure_one_size_map_eval_zero, integral_undef hint]
      simp
    exact hP ((Measure.map_eq_zero_iff (hY 0).aemeasurable).1 (by simp [(hY 0).map_eq, h1]))
  have hβ := pos_of_integrable_of_tendsto_logarithmicConfinement hconf hint
  refine (hasLDP_betaGasMeasure hV hconf hint).ae_tendsto_of_hasLaw
    (isGoodRateFunction_ofReal_mul_logarithmicEnergyRate hβ hV.lowerSemicontinuous hconf)
    (fun μ h0 ↦ hmin μ (logarithmicEnergyRate_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left
      (ENNReal.ofReal_pos.2 (half_pos hβ)).ne'))) (fun c hc ↦ ?_) hY
  -- At inverse speed `N⁻²` the bounds `exp (-c N²)` are dominated by a geometric series.
  refine (summable_geometric_of_lt_one (exp_nonneg (-c))
    (exp_lt_one_iff.2 (neg_neg_of_pos hc))).of_nonneg_of_le (fun _ ↦ exp_nonneg _) fun n ↦ ?_
  rw [← exp_natCast_mul, exp_le_exp]
  push_cast
  rw [div_inv_eq_mul]
  have hn : (n : ℝ) ≤ (n + 1) ^ 2 := by nlinarith
  nlinarith

/-- **Almost sure convergence of beta-gas empirical measures.** Let `V` be a continuous potential
whose confinement term tends to infinity, and let `μV` be the only minimizer of the energy. If, on
one probability space, `X n` is a configuration of `N = n + 1` particles with the law of the beta
gas, then almost surely the empirical measures of the `X n` converge weakly to `μV`. -/
theorem ae_tendsto_empiricalMeasureOfFintype_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) {μV : ProbabilityMeasure ℝ}
    (hmin : ∀ μ, IsMinOn (logarithmicEnergy V) univ μ → μ = μV)
    {X : ∀ n : ℕ, Ω → Fin (n + 1) → ℝ} (hX : ∀ n, HasLaw (X n) (betaGasMeasure (n + 1) β V) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalMeasureOfFintype (X n ω)) atTop (𝓝 μV) :=
  ae_tendsto_of_hasLaw_map_empiricalMeasureOfFintype hV hconf hmin fun n ↦
    (hasLaw_map measurable_empiricalMeasureOfFintype.aemeasurable).comp (hX n)

/-- **Almost sure semicircle law for Gaussian beta gases.** For the quadratic potential
`V x = x ^ 2 / 2`, if, on one probability space, `X n` is a configuration of `n + 1` particles with
the law of the Gaussian beta gas, then almost surely the empirical measures of the `X n` converge
weakly to the standard semicircle law. No sign condition on `β` is needed: for `β ≤ 0` the gas laws
are zero, which forces `P = 0`. -/
theorem ae_tendsto_empiricalMeasureOfFintype_of_hasLaw_sq_div_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ∀ n : ℕ, Ω → Fin (n + 1) → ℝ}
    (hX : ∀ n, HasLaw (X n) (betaGasMeasure (n + 1) β fun x ↦ x ^ 2 / 2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalMeasureOfFintype (X n ω)) atTop
      (𝓝 (semicircleReal 0 1).toProbabilityMeasure) :=
  ae_tendsto_empiricalMeasureOfFintype_of_hasLaw (by fun_prop)
    tendsto_logarithmicConfinement_sq_div_two
    (fun _ h ↦ isMinOn_logarithmicEnergy_sq_div_two_iff.1 h) hX

/-- **Exponential concentration of the linear statistics of the beta gas.** Let `V` be a continuous
potential whose confinement term tends to infinity, with `exp (-(β / 2) V)` integrable. For a
bounded continuous `φ` and `a` below `∫ φ dμ` at every minimizer `μ` of the energy, there is
`c > 0` such that the sum `∑ⱼ φ (yⱼ)` over the `n` particles of the beta gas is at most `n a` with
probability eventually at most `exp (-c n²)`. On this event the empirical measure lies outside the
weakly open set `{ν | a < ∫ φ dν}`, which contains every minimizer. -/
theorem exists_eventually_betaGasMeasure_setOf_sum_le_le (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ u, ‖φ u‖ ≤ C) {a : ℝ}
    (ha : ∀ μ, IsMinOn (logarithmicEnergy V) univ μ → a < ∫ u, φ u ∂(μ : Measure ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      betaGasMeasure n β V {y | ∑ j, φ (y j) ≤ n * a} ≤
        ENNReal.ofReal (exp (-c * (n : ℝ) ^ 2)) := by
  set W : Set (ProbabilityMeasure ℝ) := {ν | a < ∫ u, φ u ∂(ν : Measure ℝ)} with hW_def
  have hW : IsOpen W := isOpen_lt continuous_const
    (ProbabilityMeasure.continuous_integral_of_continuous_of_norm_le _ hφ hC)
  obtain ⟨c, hc, hconc⟩ := exists_eventually_betaGasMeasure_compl_le hV hconf hint hW
    fun μ hμ ↦ by
      rw [hW_def, mem_ofPred_eq]
      exact ha μ hμ
  refine ⟨c, hc, ?_⟩
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  refine hconc.mono fun m hm ↦ le_trans ?_ (hm.trans_eq (by rw [Nat.cast_add_one]))
  refine (measure_mono fun y hy ↦ ?_).trans
    (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable _)
  simp only [mem_ofPred_eq] at hy
  simp only [W, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_lt]
  rw [integral_empiricalMeasureOfFintype_of_measurableSingletonClass, Fintype.card_fin,
    smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
  push_cast at hy ⊢
  linarith

/-- **Concentration of the linear statistics of the beta gas.** Under the hypotheses of
`TauCeti.Probability.exists_eventually_betaGasMeasure_setOf_sum_le_le`, the sum `∑ⱼ φ (yⱼ)` over
the `n` particles of the beta gas is at most `n a` with probability tending to `0`, at the rate
`exp (-c n²)`. -/
theorem tendsto_betaGasMeasure_setOf_sum_le (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ u, ‖φ u‖ ≤ C) {a : ℝ}
    (ha : ∀ μ, IsMinOn (logarithmicEnergy V) univ μ → a < ∫ u, φ u ∂(μ : Measure ℝ)) :
    Tendsto (fun n ↦ betaGasMeasure n β V {y | ∑ j, φ (y j) ≤ n * a}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := exists_eventually_betaGasMeasure_setOf_sum_le_le hV hconf hint hφ hC ha
  have hexp : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (exp (-c * (n : ℝ) ^ 2))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (.of_forall fun _ ↦ bot_le) h

/-- **Concentration of the linear statistics of the Gaussian beta gas.** For `β > 0`, a bounded
continuous `φ` and `a < ∫ φ dσ`, where `σ` is the standard semicircle law, the sum `∑ⱼ φ (yⱼ)` over
the `n` particles of the Gaussian beta gas is at most `n a` with probability tending to `0`. -/
theorem tendsto_betaGasMeasure_sq_div_two_setOf_sum_le (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {C : ℝ} (hC : ∀ u, ‖φ u‖ ≤ C) {a : ℝ}
    (ha : a < ∫ u, φ u ∂semicircleReal 0 1) :
    Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | ∑ j, φ (y j) ≤ n * a}) atTop
      (𝓝 0) :=
  tendsto_betaGasMeasure_setOf_sum_le (by fun_prop) tendsto_logarithmicConfinement_sq_div_two
    (integrable_exp_neg_mul_sq_div_two hβ) hφ hC fun μ hμ ↦ by
      rwa [isMinOn_logarithmicEnergy_sq_div_two_iff.1 hμ, Measure.coe_toProbabilityMeasure]

end TauCeti.Probability
