/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.Normalized
public import Mathlib.Probability.HasLaw
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.LargeDeviations.RateFunction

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
two sides of the free energy, so `N⁻² log Z_N → -(β / 2) min E_V`. Dividing by `Z_N` therefore
shifts both bounds by the same constant `(β / 2) min E_V`, which turns them into the two halves of
the principle for the beta-gas probability measures.

For the quadratic potential `x ^ 2 / 2` the minimum energy is `3 / 4`, attained by the standard
semicircle law, so the rate is `(β / 2) (E_V(μ) - 3 / 4)`.

Throughout, `N = n + 1` particles are indexed by `n : ℕ` and the inverse speed is `(n + 1)⁻²`.

## Main results

* `TauCeti.Probability.le_liminf_log_betaGasPartitionFunction`: the free-energy lower bound
  `liminf N⁻² log Z_N ≥ -(β / 2) inf E_V` for a continuous potential with kernel bounded below.
* `TauCeti.Probability.tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction`: the free energy
  `N⁻² log Z_N → -(β / 2) min E_V`.
* `TauCeti.Probability.neg_coe_ofReal_mul_logarithmicEnergyRate`: the rate in the affine form
  `-(β / 2) E_V(μ) + (β / 2) min E_V`.
* `TauCeti.Probability.isGoodRateFunction_ofReal_mul_logarithmicEnergyRate`: the rate is good.
* `TauCeti.Probability.hasLDP_betaGasMeasure`: the large deviation principle.
* `TauCeti.Probability.hasLDP_betaGasMeasure_sq_div_two`: the principle for the Gaussian
  potential, with rate `(β / 2) (E_V(μ) - 3 / 4)`.
* `TauCeti.Probability.exists_eventually_betaGasMeasure_compl_le`: the empirical measure leaves
  every weakly open set containing the energy minimizers with probability at most
  `exp (-c N²)`, without a free-energy hypothesis.
* `TauCeti.Probability.ae_tendsto_empiricalMeasureOfFintype_of_hasLaw`: if the energy has a unique
  minimizer, the empirical measures of beta gases of `N = 1, 2, …` particles on one probability
  space converge almost surely to it.
* `TauCeti.Probability.ae_tendsto_empiricalMeasureOfFintype_of_hasLaw_sq_div_two`: for the
  Gaussian potential they converge almost surely to the standard semicircle law.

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

/-- **Free-energy lower bound.** For a continuous potential `V` whose confinement term tends to
infinity, with `exp (-(β / 2) V)` integrable, the partition function of `N` particles is at least
`exp (-(β / 2) N² inf E_V)` on the exponential scale `N²`:
`liminf N⁻² log Z_N ≥ -(β / 2) inf E_V`. This is the open-set lower bound of the unnormalized gas
applied to the whole space. -/
theorem le_liminf_log_betaGasPartitionFunction (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) :
    ((-(β / 2) : ℝ) : EReal) * ⨅ μ, logarithmicEnergy V μ ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop := by
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV.lowerSemicontinuous hconf
  have ha := coe_two_mul_le_logarithmicEnergyKernel fun x ↦ hb (mem_range_self x)
  have h := le_liminf_betaGasWeight_of_isOpen hV ha
    (pos_of_integrable_of_le_logarithmicEnergyKernel ha hint) isOpen_univ
  simp only [mem_univ, iInf_pos] at h
  refine h.trans_eq (liminf_congr (.of_forall fun n ↦ ?_))
  rw [Measure.map_apply measurable_empiricalMeasureOfFintype MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, betaGasPartitionFunction_def,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_betaGasWeight_of_tendsto_logarithmicConfinement hV.lowerSemicontinuous hconf
        hint (n + 1))
      (.of_forall (betaGasWeight_nonneg (n + 1) β V))]

/-- **Free energy of a continuous potential.** For a continuous potential `V` whose confinement
term tends to infinity, with `exp (-(β / 2) V)` integrable, the partition functions of `N = n + 1`
particles satisfy `N⁻² log Z_N → -(β / 2) min E_V`. -/
theorem tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) :
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop
      (𝓝 (((-(β / 2) : ℝ) : EReal) * ⨅ μ, logarithmicEnergy V μ)) :=
  tendsto_of_le_liminf_of_limsup_le (le_liminf_log_betaGasPartitionFunction hV hconf hint)
    (limsup_log_betaGasPartitionFunction_le hV.lowerSemicontinuous hconf hint)

/-- **The rate in affine form.** If the minimum energy is the real number `m`, then for `0 ≤ β`
the negated rate `-(β / 2) (E_V(μ) - m)` of a probability measure is
`-(β / 2) E_V(μ) + (β / 2) m` in `EReal`, including the value `⊥` when `E_V(μ) = ⊤` and `0 < β`. -/
theorem neg_coe_ofReal_mul_logarithmicEnergyRate (hβ : 0 ≤ β) {m : ℝ}
    (hm : ⨅ ν, logarithmicEnergy V ν = m) (μ : ProbabilityMeasure ℝ) :
    -((ENNReal.ofReal (β / 2) * logarithmicEnergyRate V μ : ℝ≥0∞) : EReal) =
      ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ + ((β / 2 * m : ℝ) : EReal) := by
  rw [logarithmicEnergyRate_def, hm]
  obtain hE | hE := eq_or_ne (logarithmicEnergy V μ) ⊤
  · rw [hE, EReal.top_sub_coe, EReal.toENNReal_top]
    rcases hβ.eq_or_lt with rfl | hβ
    · simp
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (half_pos hβ)).ne', EReal.coe_ennreal_top,
      EReal.coe_mul_top_of_neg (by linarith), EReal.bot_add]
    rfl
  obtain ⟨e, he⟩ : ∃ e : ℝ, logarithmicEnergy V μ = e :=
    ⟨_, (EReal.coe_toReal hE (logarithmicEnergy_ne_bot V μ)).symm⟩
  have hme : m ≤ e := EReal.coe_le_coe_iff.1 (hm ▸ he ▸ iInf_le _ μ)
  rw [he, ← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul (by linarith),
    EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (by linarith) (by linarith)),
    ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  ring

/-- On every set of probability measures, the affine image `-(β / 2) inf E_V + (β / 2) m` of the
energy infimum is at most the negated infimum of the rate `(β / 2) (E_V - m)`, where `m` is the
minimum energy: the shift is antitone and continuous, so it maps the infimum to a supremum. -/
private theorem coe_neg_mul_biInf_logarithmicEnergy_add_le (hβ : 0 < β) {m : ℝ}
    (hm : ⨅ ν, logarithmicEnergy V ν = m) (S : Set (ProbabilityMeasure ℝ)) :
    ((-(β / 2) : ℝ) : EReal) * (⨅ μ ∈ S, logarithmicEnergy V μ) + ((β / 2 * m : ℝ) : EReal) ≤
      -((⨅ μ ∈ S, ENNReal.ofReal (β / 2) * logarithmicEnergyRate V μ : ℝ≥0∞) : EReal) := by
  have hc : -(β / 2) < 0 := by linarith
  set φ : EReal → EReal := fun x ↦ ((-(β / 2) : ℝ) : EReal) * x + ((β / 2 * m : ℝ) : EReal)
  have hanti : Antitone φ := fun x y hxy ↦ add_le_add_left (by
    simpa only [mul_comm] using EReal.mul_le_mul_of_nonpos_right hxy
      (EReal.coe_nonpos.2 hc.le)) _
  have hcont (x : EReal) : ContinuousAt φ x := by
    have hmul : ContinuousAt (fun x : EReal ↦ ((-(β / 2) : ℝ) : EReal) * x) x :=
      (EReal.continuousAt_mul (p := ((-(β / 2) : ℝ), x))
        (.inl (EReal.coe_ne_zero.2 hc.ne)) (.inl (EReal.coe_ne_zero.2 hc.ne))
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).comp
        (continuous_const.prodMk continuous_id).continuousAt
    have hadd : ContinuousAt (fun y : EReal ↦ y + ((β / 2 * m : ℝ) : EReal))
        (((-(β / 2) : ℝ) : EReal) * x) :=
      ContinuousAt.comp (f := fun y : EReal ↦ (y, ((β / 2 * m : ℝ) : EReal)))
        (g := fun p : EReal × EReal ↦ p.1 + p.2)
        (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
        (continuousAt_id.prodMk continuousAt_const)
    exact hadd.comp hmul
  have htop : φ ⊤ = ⊥ := by
    simp only [φ, EReal.coe_mul_top_of_neg hc, EReal.bot_add]
  change φ (⨅ μ ∈ S, logarithmicEnergy V μ) ≤ _
  rw [iInf_subtype', hanti.map_iInf_of_continuousAt (hcont _) htop]
  refine iSup_le fun μ ↦ ?_
  simp only [Function.comp_apply, φ]
  rw [← neg_coe_ofReal_mul_logarithmicEnergyRate hβ.le hm, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact biInf_le _ μ.property

/-- The rate `(β / 2) (E_V - min E_V)` of the beta-gas large deviation principle is good for
`0 < β` and a lower semicontinuous potential whose confinement term tends to infinity. -/
theorem isGoodRateFunction_ofReal_mul_logarithmicEnergyRate (hβ : 0 < β)
    (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) :
    IsGoodRateFunction fun μ ↦ ENNReal.ofReal (β / 2) * logarithmicEnergyRate V μ :=
  (isGoodRateFunction_logarithmicEnergyRate hV hconf).const_mul
    (ENNReal.ofReal_pos.2 (half_pos hβ)).ne'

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
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV.lowerSemicontinuous hconf
  have ha := coe_two_mul_le_logarithmicEnergyKernel fun x ↦ hb (mem_range_self x)
  have hβ := pos_of_integrable_of_le_logarithmicEnergyKernel ha hint
  -- The minimum energy is a real number `m`.
  obtain ⟨μ₀, -, hfin⟩ := exists_isMinOn_logarithmicEnergy hV.lowerSemicontinuous hconf
  set m := (⨅ ν, logarithmicEnergy V ν).toReal
  have hm : ⨅ ν, logarithmicEnergy V ν = m := (coe_toReal_iInf_logarithmicEnergy hfin).symm
  -- The scaled free energies converge to `-(β / 2) m`.
  set z : ℕ → EReal := fun n ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
    ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))
  have hz : Tendsto z atTop (𝓝 ((-(β / 2) * m : ℝ) : EReal)) := by
    rw [EReal.coe_mul, ← hm]
    exact tendsto_coe_inv_sq_mul_log_betaGasPartitionFunction hV hconf hint
  -- Dividing by the partition function subtracts the scaled free energy.
  have hsplit (A : Set (ProbabilityMeasure ℝ)) (n : ℕ) :
      (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((betaGasMeasure (n + 1) β V).map empiricalMeasureOfFintype A) =
      -z n + (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype A) :=
    coe_mul_log_map_betaGasMeasure _ (betaGasPartitionFunction_pos_of_integrable _ _ _
      (integrable_betaGasWeight_of_tendsto_logarithmicConfinement hV.lowerSemicontinuous hconf
        hint (n + 1))) A
  refine ⟨(isGoodRateFunction_ofReal_mul_logarithmicEnergyRate hβ hV.lowerSemicontinuous
    hconf).lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · -- Lower bound: at each point of `G`, shift the local lower bound of the unnormalized gas.
    refine TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun μ hμ ↦ ?_
    have hzneg : Tendsto (fun n ↦ -z n) atTop (𝓝 ((β / 2 * m : ℝ) : EReal)) := by
      have h := (continuous_neg.tendsto _).comp hz
      rwa [← EReal.coe_neg, neg_mul, neg_neg] at h
    rw [neg_coe_ofReal_mul_logarithmicEnergyRate hβ.le hm, add_comm, funext (hsplit G)]
    exact (add_le_add hzneg.liminf_eq.ge
      (le_liminf_betaGasWeight_of_mem_nhds_of_continuous hV ha (hG.mem_nhds hμ))).trans
      EReal.le_liminf_add
  · -- Upper bound: shift the closed-set bound of the normalized gas.
    refine (limsup_betaGasMeasure_le_of_isClosed hV.lowerSemicontinuous hconf hint
      hz.liminf_eq.ge hF).trans ?_
    exact coe_neg_mul_biInf_logarithmicEnergy_add_le hβ hm F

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
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV.lowerSemicontinuous hconf
  have hβ := pos_of_integrable_of_le_logarithmicEnergyKernel
    (coe_two_mul_le_logarithmicEnergyKernel fun x ↦ hb (mem_range_self x)) hint
  obtain ⟨c, hc, h⟩ := (hasLDP_betaGasMeasure hV hconf hint).exists_eventually_measure_compl_le
    (isGoodRateFunction_ofReal_mul_logarithmicEnergyRate hβ hV.lowerSemicontinuous hconf) hU
    fun μ h0 ↦ hmin μ (logarithmicEnergyRate_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left
      (ENNReal.ofReal_pos.2 (half_pos hβ)).ne'))
  refine ⟨c, hc, h.mono fun n hn ↦ hn.trans_eq ?_⟩
  push_cast
  rw [div_inv_eq_mul, neg_mul]

/-- **Almost sure convergence to the equilibrium measure.** Let `V` be a continuous potential whose
confinement term tends to infinity, with `exp (-(β / 2) V)` integrable, and let `μV` be the only
minimizer of the energy. If, on one probability space, `X n` is a configuration of `N = n + 1`
particles with the law of the beta gas, then almost surely the empirical measures of the `X n`
converge weakly to `μV`. The probabilities of leaving a neighbourhood of `μV` are eventually at
most `exp (-c N²)`, which is summable, so the Borel–Cantelli lemma applies along a countable
neighbourhood basis (Anderson–Guionnet–Zeitouni, §2.6.1). -/
theorem ae_tendsto_empiricalMeasureOfFintype_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {μV : ProbabilityMeasure ℝ}
    (hmin : ∀ μ, IsMinOn (logarithmicEnergy V) univ μ → μ = μV)
    {X : ∀ n : ℕ, Ω → Fin (n + 1) → ℝ} (hX : ∀ n, HasLaw (X n) (betaGasMeasure (n + 1) β V) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalMeasureOfFintype (X n ω)) atTop (𝓝 μV) := by
  obtain ⟨u, hu⟩ := (𝓝 μV).exists_antitone_basis
  -- Along each basic neighbourhood, the Borel–Cantelli lemma applies to its interior.
  have hk (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      empiricalMeasureOfFintype (X n ω) ∉ (interior (u k))ᶜ := by
    obtain ⟨c, hc, h⟩ := exists_eventually_betaGasMeasure_compl_le hV hconf hint isOpen_interior
      fun μ hμ ↦ hmin μ hμ ▸ mem_interior_iff_mem_nhds.2 (hu.mem k)
    have hsum : Summable fun n : ℕ ↦ exp (-c * ((n + 1 : ℝ) ^ 2)) := by
      refine (summable_geometric_of_lt_one (exp_nonneg (-c))
        (exp_lt_one_iff.2 (neg_neg_of_pos hc))).of_nonneg_of_le (fun _ ↦ exp_nonneg _)
        fun n ↦ ?_
      rw [← exp_natCast_mul, exp_le_exp]
      have hn : (n : ℝ) ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith
    refine TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measure_le
      (s := fun n ↦ {ω | empiricalMeasureOfFintype (X n ω) ∈ (interior (u k))ᶜ})
      hsum.tsum_ofReal_lt_top (h.mono fun n hn ↦ le_of_eq_of_le ?_ hn)
    have hmeas : MeasurableSet ((interior (u k))ᶜ) := isOpen_interior.isClosed_compl.measurableSet
    rw [Measure.map_apply measurable_empiricalMeasureOfFintype hmeas, ← (hX n).map_eq,
      Measure.map_apply_of_aemeasurable (hX n).aemeasurable
        (measurable_empiricalMeasureOfFintype hmeas)]
    rfl
  filter_upwards [ae_all_iff.2 hk] with ω hω
  refine hu.tendsto_right_iff.2 fun k _ ↦ (hω k).mono fun n hn ↦ ?_
  exact interior_subset (not_not.1 hn)

/-- **Almost sure semicircle law for Gaussian beta gases.** For the quadratic potential
`V x = x ^ 2 / 2` and `0 < β`, if, on one probability space, `X n` is a configuration of `n + 1`
particles with the law of the Gaussian beta gas, then almost surely the empirical measures of the
`X n` converge weakly to the standard semicircle law. -/
theorem ae_tendsto_empiricalMeasureOfFintype_of_hasLaw_sq_div_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hβ : 0 < β) {X : ∀ n : ℕ, Ω → Fin (n + 1) → ℝ}
    (hX : ∀ n, HasLaw (X n) (betaGasMeasure (n + 1) β fun x ↦ x ^ 2 / 2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalMeasureOfFintype (X n ω)) atTop
      (𝓝 (semicircleReal 0 1).toProbabilityMeasure) :=
  ae_tendsto_empiricalMeasureOfFintype_of_hasLaw (by fun_prop)
    tendsto_logarithmicConfinement_sq_div_two (integrable_exp_neg_mul_sq_div_two hβ)
    (fun _ h ↦ isMinOn_logarithmicEnergy_sq_div_two_iff.1 h) hX

end TauCeti.Probability
