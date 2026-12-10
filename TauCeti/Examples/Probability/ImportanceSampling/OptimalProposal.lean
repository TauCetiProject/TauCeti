/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Weighted
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.NormNum

/-!
# Optimal weighting for a signed three-atom observable

The uniform target and the observable with values 1, -1, 2 have optimal proposal masses
1/4, 1/4, 1/2. Its second moment is 16/9, compared with 2 for plain sampling.
-/

public section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti.Examples

/-- All three proposal probabilities and both second moments for the signed observable. -/
theorem optimalProposal_three_atoms :
    let p := uniformOfFinset (Finset.univ : Finset (Fin 3))
    let f := fun x : Fin 3 ↦ if x = 0 then (1 : ℝ) else if x = 1 then -1 else 2
    let q := p.weighted fun x ↦ ‖f x‖₊
    q {0} = 1 / 4 ∧ q {1} = 1 / 4 ∧ q {2} = 1 / 2 ∧
      (∫⁻ x, (‖f x‖ₑ * p.rnDeriv q x) ^ 2 ∂q) = 16 / 9 ∧ (∫⁻ x, ‖f x‖ₑ ^ 2 ∂p) = 2 := by
  intro p f q
  have hp (i : Fin 3) : p {i} = (3 : ℝ≥0∞)⁻¹ := by simp [p]
  have hsum (g : Fin 3 → ℝ≥0∞) :
      (∫⁻ x, g x ∂p) = (g 0 + g 1 + g 2) * (3 : ℝ≥0∞)⁻¹ := by
    rw [lintegral_fintype, Fin.sum_univ_three]
    simp only [hp, add_mul, add_assoc]
  have hc : (∫⁻ x, ‖f x‖ₑ ∂p) = 4 / 3 := by
    rw [hsum]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [f, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_add]
  have hm (i : Fin 3) : q {i} = (4 / 3 : ℝ≥0∞)⁻¹ * (3⁻¹ * ‖f i‖ₑ) := by
    rw [weighted_apply _ _ (MeasurableSet.singleton _), lintegral_singleton, hp]
    simp only [← eNorm_eq_nnNorm, hc, mul_comm]
  have hfin (i : Fin 3) : (4 / 3 : ℝ≥0∞)⁻¹ * (3⁻¹ * ‖f i‖ₑ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
      (ENNReal.mul_ne_top (by norm_num) eNorm_ne_top)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  iterate 3
    rw [hm]
    apply (ENNReal.toReal_eq_toReal_iff' (hfin _) (by finiteness)).mp
    norm_num [f, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs]
  · have hw : AEMeasurable (fun x ↦ ‖f x‖₊) p := (measurable_of_finite _).aemeasurable
    have hconst : (fun x ↦ (‖f x‖ₑ * p.rnDeriv q x) ^ 2) =ᵐ[q] fun _ ↦ (4 / 3 : ℝ≥0∞) ^ 2 := by
      filter_upwards [rnDeriv_weighted_right p hw] with x hx
      rw [hx]
      simp only [← eNorm_eq_nnNorm, hc]
      fin_cases x <;> norm_num [f, Real.eNorm_eq_ofReal_abs]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num
    have hprob : IsProbabilityMeasure q := isProbabilityMeasure_weighted_iff.2 (by
      simp only [← eNorm_eq_nnNorm, hc]
      exact ⟨by norm_num, by finiteness⟩)
    rw [lintegral_congr_ae hconst, lintegral_const, measure_univ, mul_one]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  · rw [hsum]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [f, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_add]

end TauCeti.Examples
