/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.Defensive
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.NormNum

/-!
# A defensive mixture on two atoms

The uniform target on `Bool` is mixed equally with a point mass at `false`. For the indicator of
`true`, the proposal weights are `2/3` and `2`, and the asymptotic variance is `1/3`.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples

private noncomputable def target : Measure Bool := (2 : ℝ≥0)⁻¹ • (dirac false + dirac true)

private noncomputable def proposal : Measure Bool :=
  (2 : ℝ≥0)⁻¹ • target + (2 : ℝ≥0)⁻¹ • dirac false

private def indicator (b : Bool) : ℝ := if b then 1 else 0

private instance : IsFiniteMeasure target := by unfold target; infer_instance

private instance : IsFiniteMeasure proposal := by unfold proposal; infer_instance

private theorem target_atom (b : Bool) : target {b} = 1 / 2 := by
  cases b <;> norm_num [target, smul_apply, add_apply, ENNReal.smul_def]

private theorem proposal_atom (b : Bool) : proposal {b} = if b then 1 / 4 else 3 / 4 := by
  cases b <;> norm_num [proposal, smul_apply, add_apply, target_atom, ENNReal.smul_def] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
      ENNReal.toReal_inv] <;> norm_num

private theorem target_mean : ∫ b, indicator b ∂target = 1 / 2 := by
  rw [target, integral_smul_nnreal_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  norm_num [indicator, NNReal.smul_def]

private theorem weight (b : Bool) : target.rnDeriv proposal b = if b then 2 else 2 / 3 := by
  have hac : target ≪ proposal := by
    let a : ℝ≥0 := 2⁻¹
    have ha : a ≠ 0 := by norm_num [a]
    exact (absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 ha)).add_right _
  have h := setLIntegral_rnDeriv hac {b}
  rw [lintegral_singleton, target_atom, proposal_atom] at h
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · apply (ENNReal.mul_left_inj (c := 3 / 4) (by norm_num) (by finiteness)).mp
    rw [h]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  · apply (ENNReal.mul_left_inj (c := 1 / 4) (by norm_num) (by norm_num)).mp
    rw [h]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num

/-- For the fair target and the half-defensive proposal, the actual variance is `1/3` and the
defensive upper bound is `1/2`. -/
theorem snisAsymptoticVariance_two_atom_defensive :
    let p : Measure Bool := (2 : ℝ≥0)⁻¹ • (dirac false + dirac true)
    let q := (2 : ℝ≥0)⁻¹ • p + (2 : ℝ≥0)⁻¹ • dirac false
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    snisAsymptoticVariance p q f = 1 / 3 ∧ evariance f p / ((2 : ℝ≥0∞)⁻¹) = 1 / 2 := by
  change snisAsymptoticVariance target proposal indicator = 1 / 3 ∧
    evariance indicator target / ((2 : ℝ≥0∞)⁻¹) = 1 / 2
  constructor
  · rw [snisAsymptoticVariance_def, target_mean, lintegral_fintype, Fintype.sum_bool]
    norm_num [weight, indicator, proposal_atom, Real.eNorm_eq_ofReal_abs]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_div, ENNReal.toReal_inv]
    norm_num
  · rw [evariance, target_mean, lintegral_fintype, Fintype.sum_bool]
    norm_num [indicator, target_atom, Real.eNorm_eq_ofReal_abs]
    simp only [div_eq_mul_inv, inv_inv]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_inv]
    norm_num

-- A defensive mixture dominates its target component for every positive mixing weight.
example {α : Type*} [MeasurableSpace α] (p r : Measure α) [IsFiniteMeasure p] [IsFiniteMeasure r]
    {a : ℝ≥0} (ha : a ≠ 0) {f : α → ℝ} (hf : Measurable f) :
    snisAsymptoticVariance p (a • p + (1 - a) • r) f ≤ evariance f p / a :=
  snisAsymptoticVariance_le_div_of_smul_le ha (fun _ ↦ le_self_add) hf.aemeasurable

end TauCeti.Examples
