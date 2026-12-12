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

/-- The mass of a set under the mixture is half its Dirac mass at `allFalse` plus half its fair
Bernoulli mass. -/
theorem fixedPointMixture_apply (s : Set (ℕ → Bool)) :
    fixedPointMixture s = 2⁻¹ * Measure.dirac allFalse s + 2⁻¹ * fairBernoulli s := by
  rw [fixedPointMixture_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.one_sub_inv_two]

/-- The shift preserves the mixture. -/
theorem measurePreserving_shift_fixedPointMixture :
    MeasurePreserving (shift Bool) fixedPointMixture fixedPointMixture := by
  rw [fixedPointMixture_def]
  exact ((ergodic_dirac_of_isFixedPt measurable_shift shift_allFalse).toMeasurePreserving
    |>.smul_measure _).add_measure (measurePreserving_shift_fairBernoulli.smul_measure _)

/-- **The mixture has entropy `(log 2) / 2`**, the average of the entropies `0` of the fixed
point and `log 2` of the fair Bernoulli shift. -/
theorem measureEntropy_fixedPointMixture :
    measureEntropy fixedPointMixture (shift Bool) = ENNReal.ofReal (log 2 / 2) := by
  rw [fixedPointMixture_def, measureEntropy_smul_add_smul (ENNReal.inv_le_one.2 one_le_two)
    (ergodic_dirac_of_isFixedPt measurable_shift shift_allFalse).toMeasurePreserving
    measurePreserving_shift_fairBernoulli, measureEntropy_dirac, measureEntropy_fairBernoulli]
  simp [ENNReal.one_sub_inv_two, ENNReal.ofReal_div_of_pos two_pos, ENNReal.div_eq_inv_mul]

/-- The fair Bernoulli law has no mass at the all-`false` path: it lies in the cylinder of paths
starting with `n` copies of `false`, of mass `2⁻¹ ^ n`. -/
theorem fairBernoulli_singleton_allFalse : fairBernoulli {allFalse} = 0 := by
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2))) fun n ↦ ?_) bot_le
  have hsub : ({allFalse} : Set (ℕ → Bool)) ⊆
      Set.pi (Finset.range n : Set ℕ) fun _ ↦ {false} := by
    rintro x rfl i -
    exact Set.mem_singleton_iff.2 (allFalse_apply i)
  calc fairBernoulli {allFalse}
      ≤ fairBernoulli (Set.pi (Finset.range n : Set ℕ) fun _ ↦ {false}) := measure_mono hsub
    _ = 2⁻¹ ^ n := by
      rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ fairBit) (s := Finset.range n)
        fun _ _ ↦ measurableSet_singleton _]
      simp

/-- The fixed point has mass `1 / 2` under the mixture. -/
@[simp]
theorem fixedPointMixture_singleton : fixedPointMixture {allFalse} = 2⁻¹ := by
  rw [fixedPointMixture_apply, fairBernoulli_singleton_allFalse,
    Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  simp

/-- The fixed point has positive measure under the mixture. -/
theorem fixedPointMixture_singleton_ne_zero : fixedPointMixture {allFalse} ≠ 0 := by
  simp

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
