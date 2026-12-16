/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.Basic
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
public import TauCeti.Probability.LargeDeviations.Weak
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Large deviation upper bounds for beta-gas empirical measures

For `N` particles, the beta-gas weight is
`exp (-(β N / 2) ∑ V(xᵢ)) ∏_{i<j} |xᵢ - xⱼ| ^ β`. Away from collisions it equals
`exp (-(β / 2) (N² D(x) + ∑ V(xᵢ)))`, where `D(x)` is the off-diagonal logarithmic energy of the
configuration, the normalized sum of the weighted logarithmic kernel over ordered pairs of distinct
indices. A lower bound `e` for `D` on a set of configurations therefore bounds the weight there
by `exp (-(β / 2) N² e)` times the product weight `∏ exp (-(β / 2) V(xᵢ))`, whose integral is
the `N`-th power of `∫ exp (-(β / 2) V)`.

This file proves the upper-bound half of the large deviation estimates at speed `N²` for the law of
the empirical measure `L_N` under the unnormalized gas (Anderson–Guionnet–Zeitouni,
Theorem 2.6.1).
Capping the kernel at height `M` gives `D(x) ≥ E_M(L_N) - M / N` for the lower semicontinuous
truncated energy `E_M`; since the energy `E_V` is the supremum of the `E_M`, every real
`t < E_V(μ)` admits an open neighbourhood `U` of `μ` to which the law of `L_N` gives mass at most
`exp (-(β / 2) t N²)` on the exponential scale. The kernel also dominates the confinement term
`f(x) + f(y)`, `f(x) = V(x) / 2 - log (1 + |x|)`, so a large confinement moment of `L_N` forces
a large `D`; the confinement-moment sublevel sets are weakly compact, so these laws are
exponentially tight. A finite cover of the compact part of a closed set combines the two estimates
into the closed-set upper bound `limsup N⁻² log ∫_{L_N ∈ F} weight ≤ -(β / 2) inf_F E_V`, and the
whole space gives the free-energy bound `limsup N⁻² log Z_N ≤ -(β / 2) inf E_V`. The local lower
bound at measures with a bounded density is in
`TauCeti.Probability.Distributions.BetaGas.LargeDeviation.LowerBound`.

Throughout, `N = n + 1` particles are indexed by `n : ℕ`, the inverse speed is `(n + 1)⁻²`, and
`exp (-(β / 2) V)` is integrable and `V` is lower semicontinuous. The local bounds also take the
kernel bounded below; exponential tightness and the closed-set and free-energy bounds take `f`
tending to infinity, which gives such a kernel bound. Both hold under the growth condition
`liminf V(x) / log |x| > 2 β' / β`, `β' > 1`, `β' ≥ β`, of
`TauCeti.Probability.Distributions.BetaGas.Normalizability`.

## Main results

* `TauCeti.Probability.betaGasWeight_eq_exp_offDiag`: the weight off collisions in terms of the
  off-diagonal energy.
* `TauCeti.Probability.betaGasWeight_le_exp_mul_prod`: the pointwise bound of the weight by an
  off-diagonal energy lower bound.
* `TauCeti.Probability.setLIntegral_betaGasWeight_le`: its integrated form.
* `TauCeti.Probability.integrable_betaGasWeight_of_tendsto_logarithmicConfinement`: the weight is
  integrable for every number of particles.
* `TauCeti.Probability.map_withDensity_betaGasWeight_univ`: for an integrable weight, the law of
  the empirical measure under the unnormalized gas has total mass the partition function.
* `TauCeti.Probability.limsup_betaGasWeight_le_of_le_offDiagLogarithmicEnergy`: an off-diagonal
  energy lower bound `c - d / N` on a measurable set of measures gives the rate `-(β / 2) c`.
* `TauCeti.Probability.exists_isOpen_limsup_betaGasWeight_le`: the local upper bound at a
  measure.
* `TauCeti.Probability.isExponentiallyTight_empiricalMeasureOfFintype_betaGasWeight`: exponential
  tightness.
* `TauCeti.Probability.iInf_nhds_limsup_betaGasWeight_le`: the local upper bound in infimum form,
  with rate `-(β / 2) E_V(μ)`.
* `TauCeti.Probability.limsup_betaGasWeight_le_of_isClosed`: the closed-set upper bound.
* `TauCeti.Probability.limsup_log_betaGasPartitionFunction_le`: the free-energy upper bound.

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

/-- Off collisions, the beta-gas weight is the exponential of `-(β / 2)` times the scaled
off-diagonal energy plus one copy of the potential sum. -/
theorem betaGasWeight_eq_exp_offDiag (V : ℝ → ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    betaGasWeight n β V x = exp (-(β / 2) *
      ((n : ℝ) ^ 2 * (offDiagLogarithmicEnergy V x).toReal + ∑ i, V (x i))) := by
  classical
  have hsym := Finset.sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi
    (fun i j : Fin n ↦ log |x i - x j|) fun i j ↦ by rw [abs_sub_comm]
  have hcard := card_sq_mul_offDiagLogarithmicEnergy_add_sum V hx
  rw [Fintype.card_fin] at hcard
  rw [hcard, hsym, ← exp_log (betaGasWeight_pos n β V hx),
    log_betaGasWeight_of_injective n β V hx, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- A real lower bound `e` for the off-diagonal energy of a configuration bounds its beta-gas
weight by `exp (-(β / 2) n² e)` times the product weight `∏ exp (-(β / 2) V(xᵢ))`. -/
theorem betaGasWeight_le_exp_mul_prod (hβ : 0 ≤ β) (V : ℝ → ℝ) {n : ℕ} {x : Fin n → ℝ}
    {e : ℝ} (he : (e : EReal) ≤ offDiagLogarithmicEnergy V x) :
    betaGasWeight n β V x ≤
      exp (-(β / 2) * ((n : ℝ) ^ 2 * e)) * ∏ i, exp (-(β / 2) * V (x i)) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simp [betaGasWeight_def]
  by_cases hx : Function.Injective x
  · have hD : e ≤ (offDiagLogarithmicEnergy V x).toReal := by
      classical
      rw [offDiagLogarithmicEnergy_of_injective V hx] at he ⊢
      exact EReal.coe_le_coe_iff.mp he
    rw [betaGasWeight_eq_exp_offDiag V hx, ← exp_sum, ← exp_add, exp_le_exp, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hD (sq_nonneg (n : ℝ))
    nlinarith
  · rw [(betaGasWeight_eq_zero_iff n hβ.ne' V).mpr hx]
    positivity

/-- **Integrated weight bound.** On a measurable set of configurations whose off-diagonal energy
is at least `e`, the beta-gas weight integrates to at most
`exp (-(β / 2) n² e) (∫ exp (-(β / 2) V)) ^ n`. -/
theorem setLIntegral_betaGasWeight_le (hβ : 0 ≤ β)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) {e : ℝ} (he : ∀ x ∈ S, (e : EReal) ≤ offDiagLogarithmicEnergy V x) :
    ∫⁻ x in S, ENNReal.ofReal (betaGasWeight n β V x) ≤
      ENNReal.ofReal (exp (-(β / 2) * ((n : ℝ) ^ 2 * e)) * (∫ y, exp (-(β / 2) * V y)) ^ n) := by
  let g (x : Fin n → ℝ) : ℝ := exp (-(β / 2) * ((n : ℝ) ^ 2 * e)) * ∏ i, exp (-(β / 2) * V (x i))
  have hg : Integrable g := by
    refine Integrable.const_mul ?_ _
    rw [volume_pi]
    exact Integrable.fintype_prod fun _ ↦ hint
  calc ∫⁻ x in S, ENNReal.ofReal (betaGasWeight n β V x)
      ≤ ∫⁻ x in S, ENNReal.ofReal (g x) :=
        setLIntegral_mono' hS fun x hx ↦ ENNReal.ofReal_le_ofReal
          (betaGasWeight_le_exp_mul_prod hβ V (he x hx))
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, g x) :=
        (ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ ↦ by positivity)).symm
    _ = _ := by
        rw [integral_const_mul,
          integral_fintype_prod_volume_eq_pow (fun y ↦ exp (-(β / 2) * V y)), Fintype.card_fin]

/-- **Integrability of the weight.** For a lower semicontinuous potential `V` whose confinement
term tends to infinity, with `exp (-(β / 2) V)` integrable, the beta-gas weight of every number of
particles is integrable: the confinement term is bounded below by some `b`, so the off-diagonal
energy of `n` particles is at least `2 (n - 1) b / n`. -/
theorem integrable_betaGasWeight_of_tendsto_logarithmicConfinement (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) (n : ℕ) :
    Integrable (betaGasWeight n β V) := by
  have hβ := pos_of_integrable_of_tendsto_logarithmicConfinement hconf hint
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV hconf
  -- The confinement bound gives a uniform lower bound for the off-diagonal energy.
  have he (x : Fin n → ℝ) : ((2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 * (n * b) : ℝ) : EReal) ≤
      offDiagLogarithmicEnergy V x := by
    refine le_trans ?_ (coe_mul_sum_logarithmicConfinement_le_offDiag V x)
    rw [Fintype.card_fin, EReal.coe_le_coe_iff]
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · simpa using Finset.card_nsmul_le_sum Finset.univ _ b fun i _ ↦ hb (mem_range_self (x i))
    · rcases n with _ | n
      · simp
      · push_cast
        rw [add_sub_cancel_right]
        positivity
  have hle := setLIntegral_betaGasWeight_le hβ.le hint MeasurableSet.univ fun x _ ↦ he x
  rw [Measure.restrict_univ] at hle
  refine ⟨(measurable_betaGasWeight n β hV.measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (betaGasWeight_nonneg n β V))]
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- For an integrable weight, the law of the empirical measure under the unnormalized beta gas of
`N = n + 1` particles has total mass the partition function. -/
theorem map_withDensity_betaGasWeight_univ {n : ℕ} (hw : Integrable (betaGasWeight (n + 1) β V)) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
      empiricalMeasureOfFintype univ = ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V) := by
  rw [Measure.map_apply measurable_empiricalMeasureOfFintype MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_betaGasPartitionFunction _ _ _ hw]

/-- **Energy lower bounds give rates.** If every configuration of `N = n + 1` particles whose
empirical measure lies in a measurable set `U` has off-diagonal energy at least `c - d / N`, then
the law of the empirical measure under the unnormalized beta gas gives `U` mass at most
`exp (-(β / 2) c N²)` on the exponential scale `N²`. -/
theorem limsup_betaGasWeight_le_of_le_offDiagLogarithmicEnergy (hβ : 0 ≤ β)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {U : Set (ProbabilityMeasure ℝ)}
    (hU : MeasurableSet U) {c d : ℝ}
    (he : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), empiricalMeasureOfFintype x ∈ U →
      ((c - d / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤ offDiagLogarithmicEnergy V x) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
      ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
        empiricalMeasureOfFintype U)) atTop ≤ ((-(β / 2) * c : ℝ) : EReal) := by
  have hcd : Tendsto (fun n : ℕ ↦ c - d / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 c) := by
    simpa only [neg_div, ← sub_eq_add_neg] using
      Tendsto.add_div_natCast_add_one (tendsto_const_nhds (x := c)) (-d)
  refine TauCeti.ENNReal.limsup_coe_inv_sq_mul_log_le_of_le_exp_mul_pow
    (C := ∫ y, exp (-(β / 2) * V y)) (fun n ↦ ?_) (hcd.const_mul (-(β / 2)))
  have hS := measurable_empiricalMeasureOfFintype (κ := Fin (n + 1)) hU
  rw [Measure.map_apply measurable_empiricalMeasureOfFintype hU, withDensity_apply _ hS]
  exact (setLIntegral_betaGasWeight_le hβ hint hS fun x hx ↦ he n x hx).trans_eq
    (by rw [mul_left_comm (-(β / 2))])

/-- If the empirical measure of `x` has confinement moment, shifted by a lower bound `b` of the
confinement term `f`, above `R`, then `card ι * (R + b) ≤ ∑ f(xᵢ)`. -/
private theorem card_mul_add_le_sum_logarithmicConfinement {b R : ℝ}
    (hb : ∀ y, b ≤ logarithmicConfinement V y) {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : ENNReal.ofReal R < ∫⁻ y, ENNReal.ofReal (logarithmicConfinement V y - b)
      ∂(empiricalMeasureOfFintype x : Measure ℝ)) :
    (Fintype.card ι : ℝ) * (R + b) ≤ ∑ i, logarithmicConfinement V (x i) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hmean : ∫⁻ y, ENNReal.ofReal (logarithmicConfinement V y - b)
      ∂(empiricalMeasureOfFintype x : Measure ℝ) =
      ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (logarithmicConfinement V (x i) - b)) := by
    simp only [empiricalMeasureOfFintype_toMeasure, lintegral_finsetSum_measure,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← Finset.mul_sum]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN.le), ENNReal.ofReal_inv_of_pos hN,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hb _)]
  rw [hmean] at hx
  have hlt := (ENNReal.ofReal_lt_ofReal_iff'.mp hx).1
  rw [lt_inv_mul_iff₀ hN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hlt
  linarith

/-- **Local upper bound.** For a lower semicontinuous potential, a kernel bounded below by a
real `a` and an integrable `exp (-(β / 2) V)`, which together force `β ≥ 0`, every real `t` below
the energy of `μ` admits an open neighbourhood `U` of `μ` to which the law of the empirical
measure under the unnormalized beta gas gives mass at most `exp (-(β / 2) t N²)` on the
exponential scale `N²`. -/
theorem exists_isOpen_limsup_betaGasWeight_le (hV : LowerSemicontinuous V) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {μ : ProbabilityMeasure ℝ} {t : ℝ}
    (ht : (t : EReal) < logarithmicEnergy V μ) :
    ∃ U : Set (ProbabilityMeasure ℝ), IsOpen U ∧ μ ∈ U ∧
      limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop ≤ ((-(β / 2) * t : ℝ) : EReal) := by
  have hβ := nonneg_of_integrable_of_le_logarithmicEnergyKernel ha hint
  rw [logarithmicEnergy_eq_iSup_truncated hV.measurable ha, lt_iSup_iff] at ht
  obtain ⟨k, hk⟩ := ht
  set M := a + (k : ℝ)
  have hU : IsOpen {ν | t < truncatedLogarithmicEnergy V M ν} :=
    (lowerSemicontinuous_truncatedLogarithmicEnergy hV ha M).isOpen_preimage t
  refine ⟨_, hU, EReal.coe_lt_coe_iff.mp hk,
    limsup_betaGasWeight_le_of_le_offDiagLogarithmicEnergy hβ hint hU.measurableSet (c := t)
      (d := M) fun n x hx ↦ le_trans ?_ (coe_truncatedLogarithmicEnergy_sub_le_offDiag V M x)⟩
  rw [EReal.coe_le_coe_iff, Fintype.card_fin]
  exact sub_le_sub_right (le_of_lt hx) _

/-- **Exponential tightness.** For a lower semicontinuous confining potential with
`exp (-(β / 2) V)` integrable, which forces `β > 0`, the laws of the empirical measure under the
unnormalized beta gas are exponentially tight at inverse speed `(n + 1)⁻²`: for every level `L`
there is a weakly compact set `K` of probability measures to which they give mass at most
`exp (-L N²)` off `K` on the exponential scale `N²`. -/
theorem isExponentiallyTight_empiricalMeasureOfFintype_betaGasWeight (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0) ^ 2)⁻¹)
      (fun n ↦ (volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
        empiricalMeasureOfFintype) := by
  have hβ := pos_of_integrable_of_tendsto_logarithmicConfinement hconf hint
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV hconf
  have hb' (x : ℝ) : b ≤ logarithmicConfinement V x := hb (mem_range_self x)
  rw [isExponentiallyTight_iff]
  intro L
  set R := L / β - b
  set K := {μ : ProbabilityMeasure ℝ |
      ∫⁻ x, ENNReal.ofReal (logarithmicConfinement V x - b) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal R}
  have hK : IsCompact K :=
    isCompact_setOf_lintegral_logarithmicConfinement_le hV hconf b ENNReal.ofReal_ne_top
  have hKc : MeasurableSet Kᶜ := hK.isClosed.isOpen_compl.measurableSet
  refine ⟨K, hK, (limsup_betaGasWeight_le_of_le_offDiagLogarithmicEnergy hβ.le hint hKc
    (c := 2 * (R + b)) (d := 2 * (R + b)) fun n x hx ↦ le_trans ?_
      (coe_mul_sum_logarithmicConfinement_le_offDiag V x)).trans ?_⟩
  · have hR := card_mul_add_le_sum_logarithmicConfinement hb' (not_le.mp hx)
    rw [Fintype.card_fin] at hR ⊢
    rw [EReal.coe_le_coe_iff]
    have hcoef : 0 ≤ 2 * (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      positivity
    calc 2 * (R + b) - 2 * (R + b) / ((n + 1 : ℕ) : ℝ)
        = 2 * (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ^ 2 *
            (((n + 1 : ℕ) : ℝ) * (R + b)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hR hcoef
  · have hRb : R + b = L / β := sub_add_cancel _ _
    have hL : -(β / 2) * (2 * (L / β)) = -L := by field_simp
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff, hRb, hL]

/-- **Local upper bound in infimum form.** For a lower semicontinuous potential, a kernel bounded
below and an integrable `exp (-(β / 2) V)`, the infimum over neighbourhoods `U` of a measure `μ`
of the limsup rate of `U`, under the law of the empirical measure of the unnormalized beta gas at
speed `N²`, is at most `-(β / 2) E_V(μ)`: every value above `-(β / 2) E_V(μ)` exceeds the rate
of some neighbourhood of `μ`. The two hypotheses force `β > 0`. -/
theorem iInf_nhds_limsup_betaGasWeight_le (hV : LowerSemicontinuous V) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) (μ : ProbabilityMeasure ℝ) :
    ⨅ U ∈ 𝓝 μ, limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop ≤
      ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ := by
  have hβ := pos_of_integrable_of_le_logarithmicEnergyKernel ha hint
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  -- The real level `t = -(2 / β) r` lies below the energy and has rate `-(β / 2) t = r < c`.
  have hrt : -(β / 2) * (-(2 / β) * r) = r := by field_simp
  have ht : ((-(2 / β) * r : ℝ) : EReal) < logarithmicEnergy V μ := by
    generalize logarithmicEnergy V μ = E at hr ⊢
    induction E using EReal.rec with
    | bot =>
      rw [EReal.coe_mul_bot_of_neg (by linarith)] at hr
      exact absurd hr not_top_lt
    | coe e =>
      rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at hr
      rw [EReal.coe_lt_coe_iff]
      have h2 : -(2 / β) * r = r / (-(β / 2)) := by field_simp
      rw [h2, div_lt_iff_of_neg (by linarith)]
      linarith
    | top => exact EReal.coe_lt_top _
  obtain ⟨U, hU, hμU, hle⟩ := exists_isOpen_limsup_betaGasWeight_le hV ha hint ht
  refine (biInf_le _ (hU.mem_nhds hμU)).trans_lt (hle.trans_lt ?_)
  rwa [hrt]

/-- **Closed-set upper bound.** For a lower semicontinuous confining potential with
`exp (-(β / 2) V)` integrable, which forces `β > 0`, the law of the empirical measure under the
unnormalized beta gas gives a weakly closed set `F` of probability measures mass at most
`exp (-(β / 2) N² inf_F E_V)` on the exponential scale `N²`. -/
theorem limsup_betaGasWeight_le_of_isClosed (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) {F : Set (ProbabilityMeasure ℝ)}
    (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
      ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
        empiricalMeasureOfFintype F)) atTop ≤
      ((-(β / 2) : ℝ) : EReal) * ⨅ μ ∈ F, logarithmicEnergy V μ := by
  obtain ⟨a, ha⟩ := exists_le_logarithmicEnergyKernel hV hconf
  have hβ := pos_of_integrable_of_le_logarithmicEnergyKernel ha hint
  refine ((isExponentiallyTight_empiricalMeasureOfFintype_betaGasWeight hV hconf
    hint).limsup_coe_mul_log_le_biSup_of_isClosed
      (tendsto_inv_natCast_add_one_pow_atTop_nhds_zero two_ne_zero) hF
      fun μ _ ↦ iInf_nhds_limsup_betaGasWeight_le hV ha hint μ).trans
    (iSup₂_le fun μ hμ ↦ ?_)
  rw [mul_comm, mul_comm _ (⨅ μ ∈ F, logarithmicEnergy V μ)]
  exact EReal.mul_le_mul_of_nonpos_right (biInf_le _ hμ)
    (EReal.coe_nonpos.mpr (by linarith))

/-- **Free-energy upper bound.** For a lower semicontinuous confining potential with
`exp (-(β / 2) V)` integrable, the partition function of `N` particles is at most
`exp (-(β / 2) N² inf E_V)` on the exponential scale `N²`:
`limsup N⁻² log Z_N ≤ -(β / 2) inf E_V`. -/
theorem limsup_log_betaGasPartitionFunction_le (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop ≤
      ((-(β / 2) : ℝ) : EReal) * ⨅ μ, logarithmicEnergy V μ := by
  have h := limsup_betaGasWeight_le_of_isClosed hV hconf hint isClosed_univ
  simp only [mem_univ, iInf_pos] at h
  exact (ENNReal.limsup_coe_mul_log_mono (.of_forall fun n ↦ (map_withDensity_betaGasWeight_univ
    (integrable_betaGasWeight_of_tendsto_logarithmicConfinement hV hconf hint (n + 1))).ge)).trans h

end TauCeti.Probability
