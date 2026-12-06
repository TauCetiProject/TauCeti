/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Cantelli
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Sharpness of Cantelli's inequality

For every positive variance and every positive deviation, a centered two-point law attains the
upper-tail bound. The constant-one law also distinguishes the variance form of Paley–Zygmund
from the ordinary second-moment form at a threshold of one half.
-/

public section

open MeasureTheory Measure ProbabilityTheory

namespace TauCeti.Examples

/-- An explicit centered distribution of variance `v` attains Cantelli's upper bound at `t`.
Its support consists of the deviation threshold and the compensating lower value. -/
theorem exists_measure_attaining_cantelli {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∫ x, x ∂μ) = 0 ∧ variance id μ = v ∧
      μ.real {x | t ≤ x} = v / (v + t ^ 2) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨v / (v + t ^ 2), by
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg t])⟩⟩
  let μ := bernoulliMeasure t (-(v / t)) p
  have hm : (∫ x, x ∂μ) = 0 := by
    rw [show μ = bernoulliMeasure t (-(v / t)) p from rfl, integral_bernoulliMeasure]
    simp only [p, smul_eq_mul]
    field_simp
    ring
  refine ⟨μ, inferInstance, hm, ?_, ?_⟩
  · rw [variance_eq_integral aemeasurable_id, show (∫ x, id x ∂μ) = 0 from hm]
    simp only [id_eq, sub_zero]
    rw [show μ = bernoulliMeasure t (-(v / t)) p from rfl, integral_bernoulliMeasure]
    simp only [p, smul_eq_mul]
    field_simp
    ring
  · apply bernoulliMeasure_real_apply_of_mem_of_notMem p measurableSet_Ici (le_refl _)
    change ¬ t ≤ -(v / t)
    linarith [div_pos hv ht]

/-- At the constant-one law and threshold one half the ordinary Paley–Zygmund bound is strict. -/
theorem paleyZygmund_strict_for_constant_one :
    let μ := dirac (1 : ℝ)
    (1 - 1 / 2 : ℝ) ^ 2 * (∫ x, x ∂μ) ^ 2 <
      (∫ x, x ^ 2 ∂μ) * μ.real {x | (1 / 2 : ℝ) * ∫ z, z ∂μ < x} := by
  dsimp only
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]

end TauCeti.Examples
