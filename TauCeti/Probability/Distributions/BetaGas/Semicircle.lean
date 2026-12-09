/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
public import TauCeti.Probability.Distributions.Semicircle.LogPotential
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
minimality of the semicircle law is not proved here.

## Main results

* `TauCeti.Probability.logarithmicEnergy_semicircleReal_zero_one`: the weighted logarithmic
  energy of the standard semicircle law for `V x = x ^ 2 / 2` is `3 / 4`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, §2.6.1 and
  Lemma 2.6.2.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.Probability

/-- **The logarithmic energy of the semicircle law.** For the quadratic potential `x ^ 2 / 2`
the weighted logarithmic energy of the standard semicircle law is `3 / 4`. -/
theorem logarithmicEnergy_semicircleReal_zero_one :
    logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) (semicircleReal 0 1).toProbabilityMeasure =
      ((3 / 4 : ℝ) : EReal) := by
  have hV : Continuous fun x : ℝ ↦ x ^ 2 / 2 := by fun_prop
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV.lowerSemicontinuous
    tendsto_logarithmicConfinement_sq_div_two
  have hne : ∀ᵐ z ∂(semicircleReal 0 1).prod (semicircleReal 0 1), z.1 ≠ z.2 := by
    have := nullSingletonClass_semicircleReal 0 (v := 1) one_pos
    have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
    refine (Measure.ae_prod_iff_ae_ae hm).mpr (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa [eq_comm] using (semicircleReal 0 1).ae_ne x
  have hval := logarithmicEnergy_eq_integral_sub (semicircleReal 0 1).toProbabilityMeasure
    (coe_two_mul_le_logarithmicEnergyKernel fun x ↦ hb (mem_range_self x))
    ((integrable_pow_semicircleReal 0 1 2).div_const 2)
    (integrable_log_abs_sub_prod_semicircleReal 0 1) hne
  have hsq : ∫ x : ℝ, x ^ 2 ∂semicircleReal 0 1 = 1 := by
    simpa using integral_pow_two_mul_semicircleReal_zero 1 1
  rw [hval]
  simp only [ProbabilityMeasure.toMeasure_prod, Measure.coe_toProbabilityMeasure, integral_div,
    hsq, integral_log_abs_sub_prod_semicircleReal_zero_one]
  norm_num

end TauCeti.Probability
