/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.TriangularArray
public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Two-point laws in the local limit theorem for triangular arrays

Two applications of `TauCeti.Probability.tendsto_sqrt_mul_convolutionPower_of_eq_mean`, both with
limit law of variance `1` and lattice span `2`, so that the limit is `2 / √(2π)`; without the
factor `d = 2` it would be half of the true value.

* Row `j` is the law `(1 - p) δ₀ + p δ₂` with `p = j / (2j + 1)`, whose mean is
  `2j / (2j + 1)`. The laws vary with the row and tend to the law `½ δ₀ + ½ δ₂` of mean `1`,
  and `√(2j + 1) · P(S = 2j)` tends to `2 / √(2π)` for a sum `S` of `2j + 1` terms.
* All rows are the uniform law on `{1, 3}`. Its lattice span is `2`, although `1` and `3` have
  greatest common divisor `1`: the span is that of the coset `1 + 2ℤ`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval Filter Real
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.LocalLimitTriangularArray

/-- The third absolute moment of a two-point law on `{x, y}` is at most `|x|³ + |y|³`. -/
theorem lintegral_eNorm_pow_three_bernoulliMeasure_le (x y : ℤ) (p : I) :
    ∫⁻ k, ‖(k : ℝ)‖ₑ ^ 3 ∂Ber(x, y, p) ≤ (‖(x : ℝ)‖₊ ^ 3 + ‖(y : ℝ)‖₊ ^ 3 : ℝ≥0) := by
  rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  push_cast
  have h (q : I) (a : ℝ≥0∞) : (unitInterval.toNNReal q : ℝ≥0∞) * a ≤ a :=
    mul_le_of_le_one_left' (by exact_mod_cast q.property.2)
  exact add_le_add (h _ _) (h _ _)

/-- The uniform law on two integers at distance `2` has variance `1`. -/
theorem variance_bernoulliMeasure_half {x y : ℤ} (h : x = y + 2) :
    Var[fun k : ℤ ↦ (k : ℝ); Ber(x, y, half)] = 1 := by
  rw [variance_eq_integral (by fun_prop), integral_bernoulliMeasure, integral_bernoulliMeasure, h]
  simp [unitInterval.half]
  ring

/-- The success probability `j / (2j + 1)` of row `j`. -/
noncomputable def rowProb (j : ℕ) : I :=
  ⟨j / (2 * j + 1), by positivity, div_le_one_of_le₀ (by linarith [j.cast_nonneg (α := ℝ)])
    (by positivity)⟩

theorem tendsto_rowProb : Tendsto rowProb atTop (𝓝 half) := by
  rw [tendsto_subtype_rng]
  have h := (tendsto_natCast_div_add_atTop (2⁻¹ : ℝ)).const_mul 2⁻¹
  rw [mul_one] at h
  refine h.congr' (.of_forall fun j ↦ ?_) |>.trans (by simp [unitInterval.half])
  simp only [rowProb]
  field_simp

/-- Rows `(1 - p) δ₀ + p δ₂` with `p = j / (2j + 1)`: the sum of `2j + 1` terms equals its mean
`2j` with probability equivalent to `2 / √(2π (2j + 1))`. -/
example : Tendsto (fun j : ℕ ↦ √((2 * j + 1 : ℕ) : ℝ) *
      (Ber((2 : ℤ), 0, rowProb j).convolutionPower (2 * j + 1)).real {(2 * j : ℤ)}) atTop
    (𝓝 (2 / √(2 * π))) := by
  have hν : Ber((2 : ℤ), 0, half).HasMaximalSpan 0 2 :=
    Measure.hasMaximalSpan_bernoulliMeasure_iff.2 (by norm_num [unitInterval.half])
  have h := tendsto_sqrt_mul_convolutionPower_of_eq_mean (l := atTop)
    (N := fun j : ℕ ↦ 2 * j + 1) (μ := fun j ↦ Ber((2 : ℤ), 0, rowProb j))
    (K := fun j ↦ 2 * j) (tendsto_atTop_mono (fun j ↦ (by lia : j ≤ 2 * j + 1)) tendsto_id)
    (fun k ↦ ?_) hν (.of_forall fun j ↦ ?_)
    (.of_forall fun j ↦ lintegral_eNorm_pow_three_bernoulliMeasure_le 2 0 _)
    (.of_forall fun j ↦ by simp) (.of_forall fun j ↦ ?_)
  · simpa [variance_bernoulliMeasure_half (x := 2) (y := 0) rfl] using h
  · classical
    simp only [bernoulliMeasure_apply _ (measurableSet_singleton k)]
    have h₁ := ENNReal.tendsto_coe.2
      ((unitInterval.toNNReal_continuous.tendsto _).comp tendsto_rowProb)
    have h₂ := ENNReal.tendsto_coe.2
      (((unitInterval.toNNReal_continuous.comp continuous_symm).tendsto _).comp tendsto_rowProb)
    split_ifs
    exacts [tendsto_const_nhds, h₁, h₂, tendsto_const_nhds]
  · simp [bernoulliMeasure_def, ae_add_measure_iff, Measure.ae_smul_measure]
  · rw [integral_bernoulliMeasure]
    simp only [rowProb, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- The uniform law on `{1, 3}`: the sum of `2j` terms equals its mean `4j` with probability
equivalent to `2 / √(2π · 2j)`. -/
example : Tendsto (fun j : ℕ ↦ √((2 * j : ℕ) : ℝ) *
      (Ber((3 : ℤ), 1, half).convolutionPower (2 * j)).real {(4 * j : ℤ)}) atTop
    (𝓝 (2 / √(2 * π))) := by
  have hν : Ber((3 : ℤ), 1, half).HasMaximalSpan 1 2 :=
    Measure.hasMaximalSpan_bernoulliMeasure_iff.2 (by norm_num [unitInterval.half])
  have h := tendsto_sqrt_mul_convolutionPower_of_eq_mean (l := atTop)
    (N := fun j : ℕ ↦ 2 * j) (K := fun j ↦ 4 * j)
    (tendsto_atTop_mono (fun j ↦ (by lia : j ≤ 2 * j)) tendsto_id) (fun k ↦ tendsto_const_nhds) hν
    (.of_forall fun _ ↦ hν.ae_dvd_sub)
    (.of_forall fun _ ↦ lintegral_eNorm_pow_three_bernoulliMeasure_le 3 1 _)
    (.of_forall fun j ↦ ⟨j, by push_cast; ring⟩) (.of_forall fun j ↦ ?_)
  · simpa [variance_bernoulliMeasure_half (x := 3) (y := 1) rfl] using h
  · rw [integral_bernoulliMeasure]
    simp [unitInterval.half]
    ring

end TauCeti.Examples.LocalLimitTriangularArray
