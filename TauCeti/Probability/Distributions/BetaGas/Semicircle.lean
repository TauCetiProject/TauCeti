/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.FreeEnergyLowerBound
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
public import TauCeti.Probability.Distributions.Semicircle.LogPotential
import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.BetaGas.Normalizability
import TauCeti.Probability.Distributions.Semicircle.LocationScale
import TauCeti.Probability.Distributions.Semicircle.Moments

/-!
# The semicircle law is the Gaussian equilibrium measure

For the quadratic potential `V x = x ^ 2 / 2` of the Gaussian beta gas, the weighted logarithmic
energy `E_V(μ) = ∫ V dμ - ∫∫ log |x - y| dμ dμ` of the standard semicircle law is
`1 / 2 + 1 / 4 = 3 / 4`: the second moment of the law is `1`, and its double logarithmic
integral is `-1 / 4` (`TauCeti.Probability.integral_log_abs_sub_prod_semicircleReal_zero_one`).

The semicircle law is the unique minimizer of this energy (AGZ Lemma 2.6.2 and §2.6.2), so `3 / 4`
is the constant subtracted in the rate function of the large deviation principle for the
empirical spectral measures of the Gaussian ensembles. The proof compares a measure `μ` of finite
energy with the semicircle law `σ`. Finite energy forces a finite second moment, no atoms and an
integrable pair logarithm, and the bounded density of `σ` makes `log |x - y|` integrable against
`σ ⊗ μ`. The effective potential of `σ` satisfies `x ^ 2 / 2 - 2 ∫ log |x - y| dσ(y) ≥ 1`
(`TauCeti.Probability.integral_log_abs_sub_semicircleReal_zero_one_le`), so
`∫ V dμ ≥ 2 ∫∫ log |x - y| dσ dμ + 1`. Conditional strict positive definiteness of the logarithmic
kernel (`MeasureTheory.integral_log_abs_sub_add_le` and
`MeasureTheory.integral_log_abs_sub_add_eq_iff`) then gives `E_V(μ) ≥ 3 / 4`, with equality only
for `μ = σ`.

Taking the semicircle law as the comparison law in the free-energy lower bound gives
`liminf N⁻² log Z_N ≥ -(β / 2) (3 / 4)` for `0 < β`, where `3 / 4` is the minimum energy.

## Main results

* `TauCeti.Probability.logarithmicEnergy_semicircleReal_zero_one`: the weighted logarithmic
  energy of the standard semicircle law for `V x = x ^ 2 / 2` is `3 / 4`.
* `TauCeti.Probability.three_div_four_le_logarithmicEnergy_sq_div_two`: every probability measure
  has energy at least `3 / 4`.
* `TauCeti.Probability.logarithmicEnergy_sq_div_two_eq_three_div_four_iff` and
  `TauCeti.Probability.isMinOn_logarithmicEnergy_sq_div_two_iff`: the semicircle law is the unique
  minimizer.
* `TauCeti.Probability.iInf_logarithmicEnergy_sq_div_two` and
  `TauCeti.Probability.logarithmicEnergyRate_sq_div_two`: the minimum energy is `3 / 4`, so the
  centred rate is `E_V(μ) - 3 / 4`.
* `TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two`: the
  Gaussian free-energy lower bound `liminf N⁻² log Z_N ≥ -(β / 2) (3 / 4)`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, §2.6.1 and
  Lemma 2.6.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace TauCeti.Probability

/-- The confinement term of the quadratic potential `x ^ 2 / 2` is bounded below. -/
private theorem exists_le_logarithmicConfinement_sq_div_two :
    ∃ b : ℝ, ∀ x, b ≤ logarithmicConfinement (fun x : ℝ ↦ x ^ 2 / 2) x := by
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 / 2).lowerSemicontinuous
    tendsto_logarithmicConfinement_sq_div_two
  exact ⟨b, fun x ↦ hb (mem_range_self x)⟩

/-- The energy kernel of the quadratic potential `x ^ 2 / 2` is bounded below. -/
private theorem exists_le_logarithmicEnergyKernel_sq_div_two :
    ∃ a : ℝ, ∀ z, (a : EReal) ≤ logarithmicEnergyKernel (fun x : ℝ ↦ x ^ 2 / 2) z := by
  obtain ⟨b, hb⟩ := exists_le_logarithmicConfinement_sq_div_two
  exact ⟨_, coe_two_mul_le_logarithmicEnergyKernel hb⟩

/-- **The logarithmic energy of the semicircle law.** For the quadratic potential `x ^ 2 / 2`
the weighted logarithmic energy of the standard semicircle law is `3 / 4`. -/
theorem logarithmicEnergy_semicircleReal_zero_one :
    logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) (semicircleReal 0 1).toProbabilityMeasure =
      ((3 / 4 : ℝ) : EReal) := by
  obtain ⟨a, ha⟩ := exists_le_logarithmicEnergyKernel_sq_div_two
  have := nullSingletonClass_semicircleReal 0 (v := 1) one_pos
  have hne : ∀ᵐ z ∂(semicircleReal 0 1).prod (semicircleReal 0 1), z.1 ≠ z.2 :=
    (measure_eq_zero_iff_ae_notMem.mp (Measure.prod_graph_eq_zero measurable_id)).mono
      fun _ hz h ↦ hz h.symm
  have hval := logarithmicEnergy_eq_integral_sub (semicircleReal 0 1).toProbabilityMeasure ha
    ((integrable_pow_semicircleReal 0 1 2).div_const 2)
    (integrable_log_abs_sub_prod_semicircleReal 0 1) hne
  rw [hval]
  simp only [ProbabilityMeasure.toMeasure_prod, Measure.coe_toProbabilityMeasure, integral_div,
    integral_sq_semicircleReal_zero, NNReal.coe_one,
    integral_log_abs_sub_prod_semicircleReal_zero_one]
  norm_num

/-- Finite energy for the quadratic potential forces a finite second moment. -/
theorem integrable_sq_of_logarithmicEnergy_sq_div_two_ne_top {μ : ProbabilityMeasure ℝ}
    (hμ : logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ ≠ ⊤) :
    Integrable (fun x : ℝ ↦ x ^ 2) μ.toMeasure := by
  obtain ⟨b, hb⟩ := exists_le_logarithmicConfinement_sq_div_two
  have hconf := integrable_logarithmicConfinement_of_logarithmicEnergy_ne_top
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2 / 2) hb hμ
  refine ((hconf.const_mul 8).add (integrable_const 16)).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  have hlog : Real.log (1 + |x|) ≤ |x| := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |x|)]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x),
    logarithmicConfinement_def]
  nlinarith [sq_abs x, sq_nonneg (|x| - 4)]

/-- The comparison with the semicircle law: a measure of finite energy has real energy at least
`3 / 4`, and equality forces it to be the semicircle law. -/
private theorem exists_logarithmicEnergy_sq_div_two_eq {μ : ProbabilityMeasure ℝ}
    (hμ : logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ ≠ ⊤) :
    ∃ r : ℝ, logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ = r ∧ 3 / 4 ≤ r ∧
      (r = 3 / 4 → μ.toMeasure = semicircleReal 0 1) := by
  obtain ⟨a, ha⟩ := exists_le_logarithmicEnergyKernel_sq_div_two
  have := nullSingletonClass_of_logarithmicEnergy_ne_top hμ
  have := nullSingletonClass_semicircleReal 0 (v := 1) one_pos
  have hsq := integrable_sq_of_logarithmicEnergy_sq_div_two_ne_top hμ
  have hμμ := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha (hsq.div_const 2) hμ
  have hE := logarithmicEnergy_eq_integral_sub μ ha (hsq.div_const 2) hμμ
    (ae_fst_ne_snd_of_logarithmicEnergy_ne_top hμ)
  rw [ProbabilityMeasure.toMeasure_prod] at hμμ hE
  -- The pair logarithm is integrable against `σ ⊗ μ` for the semicircle law `σ`; both laws have
  -- a first moment, `|x| ≤ x ^ 2 + 1` for `μ`.
  have hid : Integrable (fun x : ℝ ↦ x) μ.toMeasure :=
    (hsq.add (integrable_const 1)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [sq_abs x, sq_nonneg (|x| - 1)])
  have hσμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|)
      ((semicircleReal 0 1).prod μ.toMeasure) :=
    Measure.integrable_log_abs_sub_prod_of_le_smul_volume ENNReal.ofReal_ne_top
      (semicircleReal_le_smul_volume 0 one_pos)
      (integrable_log_one_add_abs (by simpa using integrable_pow_semicircleReal 0 1 1))
      (integrable_log_one_add_abs hid)
  -- The effective potential of `σ` bounds the mixed energy by the second moment of `μ`.
  have hpot : ∫ z, Real.log |z.1 - z.2| ∂(semicircleReal 0 1).prod μ.toMeasure ≤
      ∫ y, (y ^ 2 / 4 - 1 / 2) ∂μ.toMeasure := by
    rw [integral_prod_symm _ hσμ]
    refine integral_mono hσμ.integral_prod_right ((hsq.div_const 4).sub (integrable_const _))
      fun y ↦ ?_
    have hcomm : (fun x : ℝ ↦ Real.log |x - y|) = fun x ↦ Real.log |y - x| :=
      funext fun x ↦ by rw [abs_sub_comm]
    dsimp only
    rw [hcomm]
    linarith [integral_log_abs_sub_semicircleReal_zero_one_le y]
  rw [integral_sub (hsq.div_const 4) (integrable_const _), integral_div, integral_const,
    probReal_univ, one_smul] at hpot
  have hmass : semicircleReal 0 1 univ = μ.toMeasure univ := by simp
  have hpd := integral_log_abs_sub_add_le hmass
    (integrable_log_abs_sub_prod_semicircleReal 0 1) hμμ hσμ
  rw [integral_log_abs_sub_prod_semicircleReal_zero_one] at hpd
  refine ⟨_, hE, ?_, fun h ↦ ?_⟩
  · rw [integral_div]
    linarith
  · refine ((integral_log_abs_sub_add_eq_iff hmass
      (integrable_log_abs_sub_prod_semicircleReal 0 1) hμμ hσμ).1 ?_).symm
    rw [integral_log_abs_sub_prod_semicircleReal_zero_one]
    rw [integral_div] at h
    linarith

/-- **The minimal Gaussian logarithmic energy.** For the quadratic potential `x ^ 2 / 2`, every
probability measure on `ℝ` has weighted logarithmic energy at least `3 / 4`. -/
theorem three_div_four_le_logarithmicEnergy_sq_div_two (μ : ProbabilityMeasure ℝ) :
    ((3 / 4 : ℝ) : EReal) ≤ logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ := by
  by_cases hμ : logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ = ⊤
  · rw [hμ]
    exact le_top
  obtain ⟨r, hr, h, -⟩ := exists_logarithmicEnergy_sq_div_two_eq hμ
  rw [hr]
  exact EReal.coe_le_coe_iff.mpr h

/-- **Uniqueness of the Gaussian equilibrium measure.** For the quadratic potential `x ^ 2 / 2`,
the standard semicircle law is the only probability measure of weighted logarithmic energy
`3 / 4`. -/
theorem logarithmicEnergy_sq_div_two_eq_three_div_four_iff {μ : ProbabilityMeasure ℝ} :
    logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ = ((3 / 4 : ℝ) : EReal) ↔
      μ = (semicircleReal 0 1).toProbabilityMeasure := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ logarithmicEnergy_semicircleReal_zero_one⟩
  obtain ⟨r, hr, -, heq⟩ := exists_logarithmicEnergy_sq_div_two_eq (h ▸ EReal.coe_ne_top _)
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [Measure.coe_toProbabilityMeasure]
  exact heq (EReal.coe_injective (hr.symm.trans h))

/-- **The semicircle law is the unique Gaussian equilibrium measure.** For the quadratic
potential `x ^ 2 / 2`, a probability measure minimizes the weighted logarithmic energy exactly
when it is the standard semicircle law. -/
theorem isMinOn_logarithmicEnergy_sq_div_two_iff {μ : ProbabilityMeasure ℝ} :
    IsMinOn (logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2)) univ μ ↔
      μ = (semicircleReal 0 1).toProbabilityMeasure := by
  refine ⟨fun h ↦ logarithmicEnergy_sq_div_two_eq_three_div_four_iff.1 (le_antisymm ?_
    (three_div_four_le_logarithmicEnergy_sq_div_two μ)), fun h ↦ ?_⟩
  · rw [← logarithmicEnergy_semicircleReal_zero_one]
    exact h (mem_univ _)
  · rw [h]
    intro ν _
    rw [mem_ofPred_eq, logarithmicEnergy_semicircleReal_zero_one]
    exact three_div_four_le_logarithmicEnergy_sq_div_two ν

/-- For the quadratic potential `x ^ 2 / 2`, the minimum of the weighted logarithmic energy over
probability measures on `ℝ` is `3 / 4`. -/
theorem iInf_logarithmicEnergy_sq_div_two :
    ⨅ μ, logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ = ((3 / 4 : ℝ) : EReal) :=
  le_antisymm (logarithmicEnergy_semicircleReal_zero_one ▸ iInf_le _ _)
    (le_iInf three_div_four_le_logarithmicEnergy_sq_div_two)

/-- For the quadratic potential `x ^ 2 / 2`, the centred energy rate is `E_V(μ) - 3 / 4`, the
rate of the Gaussian-ensemble spectral large deviation principle before the factor `β / 2`. -/
theorem logarithmicEnergyRate_sq_div_two (μ : ProbabilityMeasure ℝ) :
    logarithmicEnergyRate (fun x : ℝ ↦ x ^ 2 / 2) μ =
      (logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ - ((3 / 4 : ℝ) : EReal)).toENNReal := by
  rw [logarithmicEnergyRate_def, iInf_logarithmicEnergy_sq_div_two]

/-- **Gaussian free-energy lower bound.** For the quadratic potential `V x = x ^ 2 / 2` and
`0 < β`, the partition functions of `N = n + 1` particles satisfy
`liminf N⁻² log Z_N ≥ -(β / 2) (3 / 4)`; here `3 / 4` is the minimum logarithmic energy
(`TauCeti.Probability.iInf_logarithmicEnergy_sq_div_two`), attained by the standard semicircle
law (`TauCeti.Probability.logarithmicEnergy_semicircleReal_zero_one`). -/
theorem le_liminf_coe_inv_sq_mul_log_betaGasPartitionFunction_sq_div_two {β : ℝ} (hβ : 0 < β) :
    ((-(β / 2) * (3 / 4) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal
          (betaGasPartitionFunction (n + 1) β fun x ↦ x ^ 2 / 2))) atTop := by
  have h := le_liminf_coe_inv_sq_mul_log_betaGasPartitionFunction (β := β)
    (V := fun x : ℝ ↦ x ^ 2 / 2) (μ := semicircleReal 0 1) ENNReal.ofReal_ne_top
    (semicircleReal_le_smul_volume 0 one_pos) ((integrable_pow_semicircleReal 0 1 2).div_const 2)
    (integrable_log_abs_sub_prod_semicircleReal 0 1)
    (.of_forall fun n ↦ integrable_betaGasWeight_quadratic (n + 1) hβ)
  rw [integral_div, integral_sq_semicircleReal_zero,
    integral_log_abs_sub_prod_semicircleReal_zero_one] at h
  convert h using 3
  norm_num

end TauCeti.Probability
