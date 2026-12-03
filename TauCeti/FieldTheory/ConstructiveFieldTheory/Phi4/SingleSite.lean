/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# The Ising single-site measure

`TauCeti.isingMeasure` is the fair `ProbabilityTheory.bernoulliMeasure` on the two
real spins. It is a probability measure invariant under negation, and
`TauCeti.integral_isingMeasure` computes its integrals as two-point averages.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- The Ising single-site law, assigning mass `1 / 2` to each of `-1` and `1`. -/
noncomputable def isingMeasure : Measure ℝ :=
  bernoulliMeasure (-1) 1 ⟨1 / 2, by constructor <;> norm_num⟩

/-- The mass of a set under `isingMeasure` is the sum of the half-masses of its spins. -/
@[simp] theorem isingMeasure_apply {s : Set ℝ} :
    isingMeasure s = s.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) (-1) +
      s.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) 1 := by
  have h : unitInterval.symm (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) =
      ⟨1 / 2, by constructor <;> norm_num⟩ := by
    apply Subtype.ext
    norm_num [unitInterval.symm]
  rw [isingMeasure, bernoulliMeasure_def, h]
  simp only [add_apply, smul_apply, Measure.dirac_apply]
  have hhalf : ((unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ : ℝ≥0) : ℝ≥0∞) =
      (2 : ℝ≥0∞)⁻¹ := by
    rw [unitInterval.toNNReal_mk, ← ENNReal.ofReal_eq_coe_nnreal,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, one_div]
    norm_num
  simp only [ENNReal.smul_def, hhalf, ← Set.indicator_const_smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]

/-- The Ising single-site law `isingMeasure` has total mass `1`. -/
instance isingMeasure_isProbabilityMeasure : IsProbabilityMeasure isingMeasure := by
  rw [isingMeasure]
  infer_instance

/-- Negating the spin leaves `isingMeasure` invariant. -/
instance isingMeasure_isNegInvariant : isingMeasure.IsNegInvariant := by
  constructor
  ext s hs
  rw [Measure.neg_def, Measure.map_apply measurable_neg hs, isingMeasure_apply, isingMeasure_apply]
  classical
  simp only [Set.indicator, Set.mem_preimage, neg_neg]
  exact add_comm _ _

/-- The integral against `isingMeasure` is the average of the values at `-1` and `1`. -/
theorem integral_isingMeasure (f : ℝ → ℝ) : ∫ x, f x ∂isingMeasure = (f (-1) + f 1) / 2 := by
  rw [isingMeasure, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

end TauCeti
