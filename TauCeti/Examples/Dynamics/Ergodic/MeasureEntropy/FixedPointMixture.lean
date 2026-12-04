/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TopologicalEntropy.Basic
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Generator
import TauCeti.Dynamics.Ergodic.InvariantProbabilities.Extreme
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Mixture

/-!
# Worked example: the positive-set covering bound needs ergodicity

On one-sided binary paths `ℕ → Bool` with the shift, the all-`false` path
`TauCeti.MeasureEntropyExamples.allFalse` is a fixed point. Mix its Dirac mass and the fair
Bernoulli law with weights `1 / 2` each (`TauCeti.MeasureEntropyExamples.fixedPointMixture`). The
shift preserves this probability, and by affinity of the Kolmogorov–Sinai entropy its entropy is
`(log 2) / 2` (`TauCeti.MeasureEntropyExamples.measureEntropy_fixedPointMixture`). The fixed point
has measure `1 / 2`, but a single point has covering growth `0`
(`TauCeti.coverEntropyInf_singleton`). So the entropy exceeds the covering growth of a set of
positive measure
(`TauCeti.MeasureEntropyExamples.coverEntropyInf_lt_measureEntropy_fixedPointMixture`): the
bound `h_μ(T) ≤ coverEntropyInf T Y` for every `Y` with `μ Y > 0` holds for ergodic `μ`, and the
mixture is not ergodic.

The system is the disjoint union of a fixed point and a fair binary shift, realized inside the
full shift, whose all-`false` path is the fixed point.
-/

public section

open MeasureTheory Real TauCeti TauCeti.Probability Dynamics
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-- The all-`false` path. -/
def allFalse : ℕ → Bool := fun _ ↦ false

/-- Every coordinate of `allFalse` is `false`. -/
@[simp]
theorem allFalse_apply (n : ℕ) : allFalse n = false :=
  (rfl)

/-- The all-`false` path is a fixed point of the shift. -/
@[simp]
theorem shift_allFalse : shift Bool allFalse = allFalse :=
  (rfl)

/-- Half the Dirac mass at the fixed point `allFalse` and half the fair Bernoulli law. -/
noncomputable def fixedPointMixture : Measure (ℕ → Bool) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac allFalse + (1 - 2⁻¹ : ℝ≥0∞) • fairBernoulli

/-- The mixture is half the Dirac mass at `allFalse` plus half the fair Bernoulli law. -/
theorem fixedPointMixture_def :
    fixedPointMixture =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac allFalse + (1 - 2⁻¹ : ℝ≥0∞) • fairBernoulli :=
  (rfl)

/-- The shift preserves the mixture. -/
theorem measurePreserving_shift_fixedPointMixture :
    MeasurePreserving (shift Bool) fixedPointMixture fixedPointMixture := by
  refine ⟨measurable_shift, ?_⟩
  rw [fixedPointMixture_def, Measure.map_add _ _ measurable_shift, Measure.map_smul,
    Measure.map_smul,
    (ergodic_dirac_of_isFixedPt measurable_shift shift_allFalse).toMeasurePreserving.map_eq,
    measurePreserving_shift_fairBernoulli.map_eq]
  all_goals exact measurable_shift.aemeasurable

/-- **The mixture has entropy `(log 2) / 2`**, the average of the entropies `0` of the fixed
point and `log 2` of the fair Bernoulli shift. -/
theorem measureEntropy_fixedPointMixture :
    measureEntropy fixedPointMixture (shift Bool) = ENNReal.ofReal (log 2 / 2) := by
  rw [fixedPointMixture_def, measureEntropy_smul_add_smul (ENNReal.inv_le_one.2 one_le_two)
    (ergodic_dirac_of_isFixedPt measurable_shift shift_allFalse).toMeasurePreserving
    measurePreserving_shift_fairBernoulli, measureEntropy_dirac, measureEntropy_fairBernoulli]
  simp [ENNReal.one_sub_inv_two, ENNReal.ofReal_div_of_pos two_pos, ENNReal.div_eq_inv_mul]

/-- The fixed point has positive measure under the mixture. -/
theorem fixedPointMixture_singleton_ne_zero : fixedPointMixture {allFalse} ≠ 0 := by
  have h : (2⁻¹ : ℝ≥0∞) ≤ fixedPointMixture {allFalse} := by
    simp only [fixedPointMixture_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton allFalse), mul_one]
    exact le_self_add
  exact ((ENNReal.inv_pos.2 ENNReal.ofNat_ne_top).trans_le h).ne'

/-- **The positive-set covering bound fails without ergodicity.** The fixed point `allFalse` has
positive measure under the mixture and covering growth `0`, while the mixture has entropy
`(log 2) / 2 > 0`. -/
theorem coverEntropyInf_lt_measureEntropy_fixedPointMixture :
    coverEntropyInf (shift Bool) {allFalse} <
      (measureEntropy fixedPointMixture (shift Bool) : EReal) := by
  rw [coverEntropyInf_singleton, measureEntropy_fixedPointMixture, EReal.coe_ennreal_pos,
    ENNReal.ofReal_pos]
  exact div_pos (log_pos one_lt_two) two_pos

end TauCeti.MeasureEntropyExamples
