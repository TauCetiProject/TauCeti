/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.OptimalProposal
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.NormNum

/-!
# An optimal proposal for a signed observable

The uniform target on three atoms and the observable with values 1, -1, 2 have optimal proposal
masses 1/4, 1/4, 1/2. The optimum second moment is 16/9, compared with 2 for plain sampling.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples

private noncomputable def target : Measure (Fin 3) :=
  (3 : ℝ≥0)⁻¹ • (dirac 0 + dirac 1 + dirac 2)

private def obs (x : Fin 3) : ℝ := if x = 0 then 1 else if x = 1 then -1 else 2

private theorem target_lintegral (g : Fin 3 → ℝ≥0∞) :
    (∫⁻ x, g x ∂target) = (3 : ℝ≥0∞)⁻¹ * (g 0 + g 1 + g 2) := by
  simp [target, lintegral_add_measure, ENNReal.smul_def, mul_add]

private theorem norm_mass : (∫⁻ x, ‖obs x‖ₑ ∂target) = 4 / 3 := by
  rw [target_lintegral]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [obs, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_inv, ENNReal.toReal_add]

/-- All three proposal probabilities and both second moments for the signed observable. -/
theorem optimalProposal_three_atoms :
    let p : Measure (Fin 3) := (3 : ℝ≥0)⁻¹ • (dirac 0 + dirac 1 + dirac 2)
    let f := fun x : Fin 3 ↦ if x = 0 then (1 : ℝ) else if x = 1 then -1 else 2
    let q := optimalProposal p f
    q {0} = 1 / 4 ∧ q {1} = 1 / 4 ∧ q {2} = 1 / 2 ∧
      (∫⁻ x, (‖f x‖ₑ * p.rnDeriv q x) ^ 2 ∂q) = 16 / 9 ∧ (∫⁻ x, ‖f x‖ₑ ^ 2 ∂p) = 2 := by
  change optimalProposal target obs {0} = 1 / 4 ∧ optimalProposal target obs {1} = 1 / 4 ∧
    optimalProposal target obs {2} = 1 / 2 ∧
    (∫⁻ x, (‖obs x‖ₑ * target.rnDeriv (optimalProposal target obs) x) ^ 2
      ∂optimalProposal target obs) = 16 / 9 ∧ (∫⁻ x, ‖obs x‖ₑ ^ 2 ∂target) = 2
  have ht : IsFiniteMeasure target := by unfold target; infer_instance
  have hm (i : Fin 3) : optimalProposal target obs {i} =
      (4 / 3 : ℝ≥0∞)⁻¹ * ((3 : ℝ≥0∞)⁻¹ * ‖obs i‖ₑ) := by
    rw [optimalProposal_def, norm_mass, smul_apply, withDensity_apply _ (MeasurableSet.singleton _)]
    rw [lintegral_singleton]
    have ha : target {i} = 3⁻¹ := by
      fin_cases i <;> norm_num [target, smul_apply, add_apply, ENNReal.smul_def, Pi.single_apply]
    rw [ha]
    simp [smul_eq_mul, mul_comm]
  have hfin (i : Fin 3) : (4 / 3 : ℝ≥0∞)⁻¹ * (3⁻¹ * ‖obs i‖ₑ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
      (ENNReal.mul_ne_top (by norm_num) eNorm_ne_top)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    apply (ENNReal.toReal_eq_toReal_iff' (hfin _) (by finiteness)).mp
    norm_num [obs, ENNReal.toReal_mul]
  · rw [hm]
    apply (ENNReal.toReal_eq_toReal_iff' (hfin _) (by finiteness)).mp
    norm_num [obs, ENNReal.toReal_mul]
  · rw [hm]
    apply (ENNReal.toReal_eq_toReal_iff' (hfin _) (by finiteness)).mp
    norm_num [obs, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs]
  · rw [lintegral_importanceWeight_optimalProposal_sq (by fun_prop)
      (by rw [norm_mass]; finiteness), norm_mass]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  · rw [target_lintegral]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [obs, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul, ENNReal.toReal_add]

end TauCeti.Examples
