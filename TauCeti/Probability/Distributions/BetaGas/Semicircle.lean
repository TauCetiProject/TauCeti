/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.FreeEnergyLowerBound
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
public import TauCeti.Probability.Distributions.Semicircle.LogPotential
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.BetaGas.Normalizability
import TauCeti.Probability.Distributions.Semicircle.LocationScale
import TauCeti.Probability.Distributions.Semicircle.Moments

/-!
# The logarithmic energy of the semicircle law

For the quadratic potential `V x = x ^ 2 / 2` of the Gaussian beta gas, the weighted logarithmic
energy `E_V(μ) = ∫ V dμ - ∫∫ log |x - y| dμ dμ` of the standard semicircle law is
`1 / 2 + 1 / 4 = 3 / 4`: the second moment of the law is `1`, and its double logarithmic
integral is `-1 / 4` (`TauCeti.Probability.integral_log_abs_sub_prod_semicircleReal_zero_one`).

The semicircle law is the equilibrium measure of this potential (AGZ Lemma 2.6.2 and §2.6.2),
so `3 / 4` is the constant subtracted in the rate function of the large deviation principle for the
empirical spectral measures of the Gaussian ensembles. This file evaluates the energy; the
minimality of the semicircle law is not proved here. Taking the semicircle law as the comparison
law in the free-energy lower bound gives `liminf N⁻² log Z_N ≥ -(β / 2) (3 / 4)` for `0 < β`.

## Main results

* `TauCeti.Probability.logarithmicEnergy_semicircleReal_zero_one`: the weighted logarithmic
  energy of the standard semicircle law for `V x = x ^ 2 / 2` is `3 / 4`.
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

/-- **The logarithmic energy of the semicircle law.** For the quadratic potential `x ^ 2 / 2`
the weighted logarithmic energy of the standard semicircle law is `3 / 4`. -/
theorem logarithmicEnergy_semicircleReal_zero_one :
    logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) (semicircleReal 0 1).toProbabilityMeasure =
      ((3 / 4 : ℝ) : EReal) := by
  have hV : Continuous fun x : ℝ ↦ x ^ 2 / 2 := by fun_prop
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV.lowerSemicontinuous
    tendsto_logarithmicConfinement_sq_div_two
  have := nullSingletonClass_semicircleReal 0 (v := 1) one_pos
  have hne : ∀ᵐ z ∂(semicircleReal 0 1).prod (semicircleReal 0 1), z.1 ≠ z.2 :=
    (measure_eq_zero_iff_ae_notMem.mp (Measure.prod_graph_eq_zero measurable_id)).mono
      fun _ hz h ↦ hz h.symm
  have hval := logarithmicEnergy_eq_integral_sub (semicircleReal 0 1).toProbabilityMeasure
    (coe_two_mul_le_logarithmicEnergyKernel fun x ↦ hb (mem_range_self x))
    ((integrable_pow_semicircleReal 0 1 2).div_const 2)
    (integrable_log_abs_sub_prod_semicircleReal 0 1) hne
  rw [hval]
  simp only [ProbabilityMeasure.toMeasure_prod, Measure.coe_toProbabilityMeasure, integral_div,
    integral_sq_semicircleReal_zero, NNReal.coe_one,
    integral_log_abs_sub_prod_semicircleReal_zero_one]
  norm_num

/-- **Gaussian free-energy lower bound.** For the quadratic potential `V x = x ^ 2 / 2` and
`0 < β`, the partition functions of `N = n + 1` particles satisfy
`liminf N⁻² log Z_N ≥ -(β / 2) (3 / 4)`; here `3 / 4` is the logarithmic energy of the standard
semicircle law (`TauCeti.Probability.logarithmicEnergy_semicircleReal_zero_one`). -/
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
