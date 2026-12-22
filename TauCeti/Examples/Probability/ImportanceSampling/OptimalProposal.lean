/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.OptimalProposal
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.NormNum

/-!
# Optimal weighting for a signed three-atom observable

The uniform target and the observable with values 1, -1, 2 have optimal proposal masses
1/4, 1/4, 1/2. The attainment identity `TauCeti.lintegral_mul_isWeight_optimalProposal_sq`
gives its second moment of 16/9, compared with 2 for plain sampling.
-/

public section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti.Examples

/-- The optimal proposal masses, its importance-weighted second moment, and the second moment
of the unweighted observable under the uniform target. -/
theorem optimalProposal_three_atoms :
    let p := uniformOfFinset (Finset.univ : Finset (Fin 3))
    let f := fun x : Fin 3 ↦ if x = 0 then (1 : ℝ) else if x = 1 then -1 else 2
    let q := optimalProposal p f
    q {0} = 1 / 4 ∧ q {1} = 1 / 4 ∧ q {2} = 1 / 2 ∧
      (∫⁻ x, ‖f x * isWeight p q x‖ₑ ^ 2 ∂q) = 16 / 9 ∧ (∫⁻ x, ‖f x‖ₑ ^ 2 ∂p) = 2 := by
  intro p f q
  have hp (i : Fin 3) : p {i} = (3 : ℝ≥0∞)⁻¹ := by simp [p]
  have hsum (g : Fin 3 → ℝ≥0∞) :
      (∫⁻ x, g x ∂p) = (g 0 + g 1 + g 2) * (3 : ℝ≥0∞)⁻¹ := by
    rw [lintegral_fintype, Fin.sum_univ_three]
    simp only [hp, add_mul, add_assoc]
  have ofRealEq {u v : ℝ≥0∞} (hu : u ≠ ∞) (hv : v ≠ ∞) :=
    (ENNReal.toReal_eq_toReal_iff' hu hv).mp
  have hc : (∫⁻ x, ‖f x‖ₑ ∂p) = 4 / 3 := by
    rw [hsum]
    apply ofRealEq (by finiteness) (by finiteness)
    norm_num [f, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_add]
  have hm (i : Fin 3) : q {i} = (4 / 3 : ℝ≥0∞)⁻¹ * (‖f i‖ₑ * 3⁻¹) := by
    rw [optimalProposal_apply _ _ (MeasurableSet.singleton _), lintegral_singleton, hp, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  iterate 3
    apply ofRealEq (measure_ne_top _ _) (by finiteness)
    rw [hm]
    norm_num [f, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs]
  · rw [lintegral_mul_isWeight_optimalProposal_sq (measurable_of_finite _).aemeasurable
      (by rw [hc]; finiteness), hc]
    apply ofRealEq (by finiteness) (by finiteness)
    norm_num
  · rw [hsum]
    apply ofRealEq (by finiteness) (by finiteness)
    norm_num [f, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_add]

end TauCeti.Examples
