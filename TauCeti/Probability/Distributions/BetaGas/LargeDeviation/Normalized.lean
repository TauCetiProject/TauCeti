/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.LowerBound
public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.UpperBound
public import TauCeti.Probability.Distributions.BetaGas.Semicircle
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Probability.Distributions.BetaGas.Normalizability

/-!
# Normalized large deviation bounds for beta-gas empirical measures

The closed-set upper bound of
`TauCeti.Probability.Distributions.BetaGas.LargeDeviation.UpperBound` and the local lower bound of
`TauCeti.Probability.Distributions.BetaGas.LargeDeviation.LowerBound` concern the law of the
empirical measure `L_N` under the unnormalized gas, whose total mass is the partition function
`Z_N`. The beta-gas probability measure divides this law by `Z_N`, so on the exponential scale
`N²` its rates are the unnormalized ones minus the free energy `N⁻² log Z_N`. A lower bound
`liminf N⁻² log Z_N ≥ -(β / 2) m` therefore gives
`limsup N⁻² log P_N(L_N ∈ F) ≤ -(β / 2) (inf_F E_V - m)` for every weakly closed `F`, and an upper
bound `limsup N⁻² log Z_N ≤ -(β / 2) m` gives
`liminf N⁻² log P_N(L_N ∈ U) ≥ -(β / 2) (E_V(μ) - m)` for every neighbourhood `U` of a measure `μ`
with a bounded density (Anderson–Guionnet–Zeitouni, Theorem 2.6.1, whose rate is
`(β / 2) (E_V - min E_V)`).

Take `m` to be the minimum energy. The centred energy is a good rate function vanishing only at
the minimizers of the energy, so its infimum off a weakly open set `U` containing every minimizer
is positive. Given the free-energy lower bound at `m`, the empirical measure therefore leaves `U`
with probability tending to `0`: it converges in probability to the set of equilibrium measures.

For a continuous potential whose confinement term tends to infinity, the free-energy lower bound
`TauCeti.Probability.le_liminf_log_betaGasPartitionFunction` and the upper bound
`TauCeti.Probability.limsup_log_betaGasPartitionFunction_le` give the free energy
`N⁻² log Z_N → -(β / 2) inf E_V`. For the Gaussian potential `V x = x ^ 2 / 2` the infimum is
`m = 3 / 4`, attained only by the standard semicircle law. The free energy therefore
converges, `N⁻² log Z_N → -(β / 2) (3 / 4)`, both normalized bounds hold with `m = 3 / 4`, and
the empirical measure converges in probability to the semicircle law.

Throughout, `N = n + 1` particles are indexed by `n : ℕ` and the inverse speed is `(n + 1)⁻²`.

## Main results

* `TauCeti.Probability.limsup_betaGasMeasure_le_of_isClosed`: the closed-set upper bound for the
  normalized beta gas, given a free-energy lower bound.
* `TauCeti.Probability.le_liminf_betaGasMeasure_of_le_liminf_betaGasWeight`: given a free-energy
  upper bound, a liminf bound for the unnormalized gas shifts to the normalized gas.
* `TauCeti.Probability.le_liminf_betaGasMeasure_of_mem_nhds`: the local lower bound for the
  normalized beta gas at a measure with a bounded density, given a free-energy upper bound.
* `TauCeti.Probability.tendsto_betaGasMeasure_compl`: given a free-energy lower bound at the
  minimum energy, the empirical measure converges in probability to the energy minimizers.
* `TauCeti.Probability.tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction`: for a continuous
  potential whose confinement term tends to infinity, the free energy
  `N⁻² log Z_N → -(β / 2) inf E_V`.
* `TauCeti.Probability.tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two` and
  `TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two`: the
  Gaussian free energy `N⁻² log Z_N → -(β / 2) (3 / 4)` and its lower half.
* `TauCeti.Probability.limsup_betaGasMeasure_sq_div_two_le_of_isClosed`: the closed-set upper
  bound for the normalized Gaussian beta gas, with rate `(β / 2) (inf_F E_V - 3 / 4)`.
* `TauCeti.Probability.le_liminf_betaGasMeasure_sq_div_two_of_mem_nhds`: the local lower bound
  for the normalized Gaussian beta gas at a measure with a bounded density.
* `TauCeti.Probability.tendsto_betaGasMeasure_sq_div_two_compl`: the empirical measure of the
  Gaussian beta gas converges in probability to the standard semicircle law.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.1, Theorem 2.6.1 and its proof, pp. 73–79.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ}

/-- Dividing the law of the empirical measure by a positive partition function subtracts the
scaled free energy from the scaled logarithm of every mass. -/
theorem coe_mul_log_map_betaGasMeasure (e : ℝ≥0) {n : ℕ}
    (hpos : 0 < betaGasPartitionFunction (n + 1) β V) (A : Set (ProbabilityMeasure ℝ)) :
    ((e : ℝ) : EReal) * ENNReal.log ((betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype A) =
      -(((e : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) +
        ((e : ℝ) : EReal) * ENNReal.log
          ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
            empiricalMeasureOfFintype A) := by
  rw [betaGasMeasure_eq_inv_smul_withDensity _ _ _ hpos, Measure.map_smul, smul_apply,
    smul_eq_mul, ENNReal.log_mul_add, ENNReal.log_inv,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 e.coe_nonneg)
      (EReal.coe_ne_top _), mul_neg]
  exact measurable_empiricalMeasureOfFintype.aemeasurable

/-- **Closed-set upper bound for the normalized beta gas.** Let `V` be a lower semicontinuous
confining potential with `exp (-(β / 2) V)` integrable. If the free energy satisfies
`liminf N⁻² log Z_N ≥ -(β / 2) m`, then the law of the empirical measure under the beta-gas
probability measure gives a weakly closed set `F` of probability measures mass at most
`exp (-(β / 2) N² (inf_F E_V - m))` on the exponential scale `N²`. -/
theorem limsup_betaGasMeasure_le_of_isClosed (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {m : ℝ}
    (hZ : ((-(β / 2) * m : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop)
    {F : Set (ProbabilityMeasure ℝ)} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log ((betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype F)) atTop ≤
      ((-(β / 2) : ℝ) : EReal) * (⨅ μ ∈ F, logarithmicEnergy V μ) + ((β / 2 * m : ℝ) : EReal) := by
  -- The free energies, scaled by the inverse speed.
  set z : ℕ → EReal := fun n ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
    ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))
  -- A finite free-energy lower bound forces the partition functions to be eventually positive.
  have hpos : ∀ᶠ n in atTop, 0 < betaGasPartitionFunction (n + 1) β V :=
    (ENNReal.eventually_pos_of_bot_lt_liminf_coe_mul_log ((EReal.bot_lt_coe _).trans_le hZ)
      (.of_forall fun _ ↦ by positivity)).mono fun _ ↦ ENNReal.ofReal_pos.1
  -- Dividing by the partition function subtracts the scaled free energy.
  have hsplit : ∀ᶠ n : ℕ in atTop, (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log ((betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype F) =
      -z n + (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype F) := by
    filter_upwards [hpos] with n hn
    exact coe_mul_log_map_betaGasMeasure _ hn F
  have hzle : limsup (fun n ↦ -z n) atTop ≤ ((β / 2 * m : ℝ) : EReal) := by
    rw [← Pi.neg_def, EReal.limsup_neg,
      ← neg_neg ((β / 2 * m : ℝ) : EReal), EReal.neg_le_neg_iff, ← EReal.coe_neg]
    exact le_of_eq_of_le (by ring_nf) hZ
  have hW := limsup_betaGasWeight_le_of_isClosed hV hconf hint hF
  rw [limsup_congr hsplit]
  by_cases hc : ((-(β / 2) : ℝ) : EReal) * ⨅ μ ∈ F, logarithmicEnergy V μ = ⊤
  · rw [hc, EReal.top_add_coe]
    exact le_top
  exact (EReal.limsup_add_le (.inr (ne_top_of_le_ne_top hc hW))
    (.inl (ne_top_of_le_ne_top (EReal.coe_ne_top _) hzle))).trans
    ((add_le_add hzle hW).trans_eq (add_comm _ _))

/-- **Normalizing a lower bound.** Let the weights of `N = n + 1` particles be eventually
integrable, and let the free energy satisfy `limsup N⁻² log Z_N ≤ -(β / 2) m`. Then a lower bound
`L` for the liminf rate at speed `N²` of a set `U` under the unnormalized gas gives the lower bound
`L + (β / 2) m` under the beta-gas probability measure. -/
theorem le_liminf_betaGasMeasure_of_le_liminf_betaGasWeight {m : ℝ}
    (hZ : limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop ≤
      ((-(β / 2) * m : ℝ) : EReal))
    (hw : ∀ᶠ n : ℕ in atTop, Integrable (betaGasWeight (n + 1) β V))
    {U : Set (ProbabilityMeasure ℝ)} {L : EReal}
    (hL : L ≤ liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
      ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
        empiricalMeasureOfFintype U)) atTop) :
    L + ((β / 2 * m : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype U)) atTop := by
  -- The free energies, scaled by the inverse speed.
  set z : ℕ → EReal := fun n ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
    ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))
  have hzle : ((β / 2 * m : ℝ) : EReal) ≤ liminf (fun n ↦ -z n) atTop := by
    rw [← Pi.neg_def, EReal.liminf_neg,
      ← neg_neg ((β / 2 * m : ℝ) : EReal), EReal.neg_le_neg_iff, ← EReal.coe_neg]
    exact hZ.trans_eq (by ring_nf)
  -- Dividing by the partition function subtracts the scaled free energy.
  rw [liminf_congr (hw.mono fun n hn ↦ coe_mul_log_map_betaGasMeasure _
    (betaGasPartitionFunction_pos_of_integrable _ _ _ hn) U)]
  exact (add_comm _ _).trans_le ((add_le_add hzle hL).trans EReal.le_liminf_add)

/-- **Local lower bound for the normalized beta gas at a measure with a bounded density.** Let `V`
have kernel bounded below, let the weights of `N = n + 1` particles be eventually integrable, and
let the free energy satisfy `limsup N⁻² log Z_N ≤ -(β / 2) m`. If a probability measure
`μ ≤ c • volume`, for a finite `c`, integrates `V`, then under the law of the empirical measure of
the beta-gas probability measure every neighbourhood `U` of `μ` has liminf rate at speed `N²` at
least `-(β / 2) (E_V(μ) - m)`. -/
theorem le_liminf_betaGasMeasure_of_mem_nhds {m : ℝ}
    (hZ : limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop ≤
      ((-(β / 2) * m : ℝ) : EReal))
    (hw : ∀ᶠ n : ℕ in atTop, Integrable (betaGasWeight (n + 1) β V))
    {μ : ProbabilityMeasure ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞) (hμ : (μ : Measure ℝ) ≤ c • volume)
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (hV : Integrable V μ)
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ) :
    ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ + ((β / 2 * m : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype U)) atTop :=
  le_liminf_betaGasMeasure_of_le_liminf_betaGasWeight hZ hw
    (le_liminf_betaGasWeight_of_mem_nhds hc hμ ha hV hU)

/-- **Convergence to the equilibrium measures.** Let `V` be a lower semicontinuous confining
potential with `exp (-(β / 2) V)` integrable, let `m` be its minimum logarithmic energy, and let
the free energy satisfy `liminf N⁻² log Z_N ≥ -(β / 2) m`. Then for every weakly open set `U` of
probability measures containing every minimizer of the energy, the probability that the empirical
measure of the beta gas of `N = n + 1` particles lies outside `U` tends to `0`. -/
theorem tendsto_betaGasMeasure_compl (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {m : ℝ}
    (hm : ⨅ μ, logarithmicEnergy V μ = m)
    (hZ : ((-(β / 2) * m : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop)
    {U : Set (ProbabilityMeasure ℝ)} (hU : IsOpen U)
    (hmin : ∀ μ, IsMinOn (logarithmicEnergy V) univ μ → μ ∈ U) :
    Tendsto (fun n : ℕ ↦ (betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype Uᶜ) atTop
      (𝓝 0) := by
  -- The kernel is bounded below, so the integrable weight forces `0 < β`.
  have hβ := pos_of_integrable_of_tendsto_logarithmicConfinement hconf hint
  -- The centred energy is a good rate function vanishing only at the minimizers.
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 <|
    (isGoodRateFunction_logarithmicEnergyRate hV hconf).biInf_pos hU.isClosed_compl
      fun μ hμ h0 ↦ hμ (hmin μ (logarithmicEnergyRate_eq_zero_iff.1 h0))
  -- Off `U` the energy is at least `m + r`.
  have hE : ((m + r : ℝ) : EReal) ≤ ⨅ μ ∈ Uᶜ, logarithmicEnergy V μ := by
    refine le_iInf₂ fun μ hμ ↦ ?_
    have h := hr.trans_le (biInf_le _ hμ)
    rw [← not_le, logarithmicEnergyRate_le_iff, hm, not_le] at h
    refine le_of_eq_of_le ?_ h.le
    rw [EReal.coe_add, add_comm, EReal.coe_nnreal_eq_coe_real]
  have hr0' : (0 : ℝ) < r := NNReal.coe_pos.2 (ENNReal.coe_pos.1 hr0)
  have hlt : ((-(β / 2) : ℝ) : EReal) * (⨅ μ ∈ Uᶜ, logarithmicEnergy V μ) +
      ((β / 2 * m : ℝ) : EReal) < 0 := by
    calc _ ≤ ((-(β / 2) : ℝ) : EReal) * ((m + r : ℝ) : EReal) + ((β / 2 * m : ℝ) : EReal) := by
          refine add_le_add ?_ le_rfl
          rw [mul_comm, mul_comm _ ((m + r : ℝ) : EReal)]
          exact EReal.mul_le_mul_of_nonpos_right hE (EReal.coe_nonpos.2 (by linarith))
      _ < 0 := by
          rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_neg']
          nlinarith
  exact ENNReal.tendsto_zero_of_limsup_coe_mul_log_lt_zero
    (ε := fun n : ℕ ↦ ((n + 1 : ℝ≥0) ^ 2)⁻¹)
    (tendsto_inv_natCast_add_one_pow_atTop_nhds_zero two_ne_zero)
    ((limsup_betaGasMeasure_le_of_isClosed hV hconf hint hZ hU.isClosed_compl).trans_lt hlt)

/-- **Free energy of a continuous potential.** For a continuous potential `V` whose confinement
term tends to infinity, with `exp (-(β / 2) V)` integrable, the partition functions of `N = n + 1`
particles satisfy `N⁻² log Z_N → -(β / 2) inf E_V`. -/
theorem tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) :
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop
      (𝓝 (((-(β / 2) : ℝ) : EReal) * ⨅ μ, logarithmicEnergy V μ)) :=
  tendsto_of_le_liminf_of_limsup_le (le_liminf_log_betaGasPartitionFunction hV hconf hint)
    (limsup_log_betaGasPartitionFunction_le hV.lowerSemicontinuous hconf hint)

/-- **Gaussian free energy.** For the quadratic potential `V x = x ^ 2 / 2` and `0 < β`, the
partition functions of `N = n + 1` particles satisfy `N⁻² log Z_N → -(β / 2) (3 / 4)`; here
`3 / 4` is the minimum logarithmic energy, attained by the standard semicircle law. -/
theorem tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal
        (betaGasPartitionFunction (n + 1) β fun x ↦ x ^ 2 / 2))) atTop
      (𝓝 ((-(β / 2) * (3 / 4) : ℝ) : EReal)) := by
  have h := tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction (β := β) (by fun_prop)
    tendsto_logarithmicConfinement_sq_div_two (integrable_exp_neg_mul_sq_div_two hβ)
  rwa [iInf_logarithmicEnergy_sq_div_two, ← EReal.coe_mul] at h

/-- **Gaussian free-energy lower bound.** For the quadratic potential `V x = x ^ 2 / 2` and
`0 < β`, the partition functions of `N = n + 1` particles satisfy
`liminf N⁻² log Z_N ≥ -(β / 2) (3 / 4)`; here `3 / 4` is the minimum logarithmic energy
(`TauCeti.Probability.iInf_logarithmicEnergy_sq_div_two`). -/
theorem le_liminf_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two (hβ : 0 < β) :
    ((-(β / 2) * (3 / 4) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal
          (betaGasPartitionFunction (n + 1) β fun x ↦ x ^ 2 / 2))) atTop :=
  (tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two hβ).liminf_eq.ge

/-- **Closed-set upper bound for the normalized Gaussian beta gas.** For the quadratic potential
`V x = x ^ 2 / 2` and `0 < β`, the law of the empirical measure under the beta-gas probability
measure gives a weakly closed set `F` of probability measures mass at most
`exp (-(β / 2) N² (inf_F E_V - 3 / 4))` on the exponential scale `N²`. -/
theorem limsup_betaGasMeasure_sq_div_two_le_of_isClosed (hβ : 0 < β)
    {F : Set (ProbabilityMeasure ℝ)} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log ((betaGasMeasure (n + 1) β fun x ↦ x ^ 2 / 2).map
        empiricalMeasureOfFintype F)) atTop ≤
      ((-(β / 2) : ℝ) : EReal) * (⨅ μ ∈ F, logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ) +
        ((β / 2 * (3 / 4) : ℝ) : EReal) :=
  limsup_betaGasMeasure_le_of_isClosed lowerSemicontinuous_sq_div_two
    tendsto_logarithmicConfinement_sq_div_two (integrable_exp_neg_mul_sq_div_two hβ)
    (le_liminf_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two hβ) hF

/-- **Local lower bound for the normalized Gaussian beta gas.** For the quadratic potential
`V x = x ^ 2 / 2` and `0 < β`, let a probability measure `μ ≤ c • volume`, for a finite `c`,
integrate `V`. Then under the law of the empirical measure of the Gaussian beta gas every
neighbourhood `U` of `μ` has liminf rate at speed `N²` at least `-(β / 2) (E_V(μ) - 3 / 4)`. -/
theorem le_liminf_betaGasMeasure_sq_div_two_of_mem_nhds (hβ : 0 < β) {μ : ProbabilityMeasure ℝ}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hμ : (μ : Measure ℝ) ≤ c • volume)
    (hV : Integrable (fun x : ℝ ↦ x ^ 2 / 2) μ) {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ) :
    ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ +
        ((β / 2 * (3 / 4) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) β fun x ↦ x ^ 2 / 2).map
          empiricalMeasureOfFintype U)) atTop := by
  obtain ⟨a, ha⟩ := exists_le_logarithmicEnergyKernel_sq_div_two
  exact le_liminf_betaGasMeasure_of_mem_nhds
    (tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two hβ).limsup_eq.le
    (.of_forall fun n ↦ integrable_betaGasWeight_quadratic (n + 1) hβ) hc hμ ha hV hU

/-- **Convergence to the equilibrium measure.** For the quadratic potential `x ^ 2 / 2` and
`0 < β`, the empirical measure of the Gaussian beta gas of `N = n + 1` particles converges in
probability to the standard semicircle law: for every weakly open set `U` of probability measures
containing the semicircle law, the probability that the empirical measure lies outside `U` tends
to `0`. -/
theorem tendsto_betaGasMeasure_sq_div_two_compl (hβ : 0 < β) {U : Set (ProbabilityMeasure ℝ)}
    (hU : IsOpen U) (hσ : (semicircleReal 0 1).toProbabilityMeasure ∈ U) :
    Tendsto (fun n : ℕ ↦ (betaGasMeasure (n + 1) β fun x ↦ x ^ 2 / 2).map
      empiricalMeasureOfFintype Uᶜ) atTop (𝓝 0) :=
  tendsto_betaGasMeasure_compl lowerSemicontinuous_sq_div_two
    tendsto_logarithmicConfinement_sq_div_two (integrable_exp_neg_mul_sq_div_two hβ)
    iInf_logarithmicEnergy_sq_div_two
    (le_liminf_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two hβ) hU
    fun _ h ↦ isMinOn_logarithmicEnergy_sq_div_two_iff.1 h ▸ hσ

end TauCeti.Probability
