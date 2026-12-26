/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.TriangularArray
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Two-point laws in the local limit theorem for triangular arrays

Two applications of
`TauCeti.Probability.tendsto_sqrt_mul_convolutionPower_real_singleton_of_eq_mean`, both with limit
law of variance `1` and lattice span `2`, so that the limit is `2 / √(2π)`; without the factor
`d = 2` it would be half of the true value.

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

/-- Rows `(1 - p) δ₀ + p δ₂` with `p = j / (2j + 1)`: the sum of `2j + 1` terms equals its mean
`2j` with probability equivalent to `2 / √(2π (2j + 1))`. -/
example {p : ℕ → I} (hp : ∀ j, (p j : ℝ) = j / (2 * j + 1)) :
    Tendsto (fun j : ℕ ↦ √((2 * j + 1 : ℕ) : ℝ) *
      (Ber((2 : ℤ), 0, p j).convolutionPower (2 * j + 1)).real {(2 * j : ℤ)}) atTop
    (𝓝 (2 / √(2 * π))) := by
  have hlim : Tendsto p atTop (𝓝 half) := by
    rw [tendsto_subtype_rng]
    have h := (tendsto_natCast_div_add_atTop (2⁻¹ : ℝ)).const_mul 2⁻¹
    rw [mul_one] at h
    refine h.congr' (.of_forall fun j ↦ ?_) |>.trans (by simp [unitInterval.half])
    rw [hp]
    field_simp
  have hν : Ber((2 : ℤ), 0, half).HasMaximalSpan 0 2 :=
    Measure.hasMaximalSpan_bernoulliMeasure_iff.2 (by norm_num [unitInterval.half])
  have h := tendsto_sqrt_mul_convolutionPower_real_singleton_of_eq_mean (l := atTop)
    (N := fun j : ℕ ↦ 2 * j + 1) (μ := fun j ↦ Ber((2 : ℤ), 0, p j))
    (K := fun j ↦ 2 * j) (tendsto_atTop_mono (fun j ↦ (by lia : j ≤ 2 * j + 1)) tendsto_id)
    (fun k ↦ ?_) hν (.of_forall fun j ↦ ?_)
    (C := ‖((2 : ℤ) : ℝ)‖₊ ^ 3) (.of_forall fun j ↦ ?_)
    (.of_forall fun j ↦ by simp) (.of_forall fun j ↦ ?_)
  · have hvar : Var[fun k : ℤ ↦ (k : ℝ); Ber((2 : ℤ), 0, half)] = 1 := by
      rw [variance_bernoulliMeasure]
      norm_num [unitInterval.half]
    simpa [hvar] using h
  · -- The masses at `2`, at `0` and at any other point `k`.
    have h₁ := ENNReal.tendsto_coe.2
      ((unitInterval.toNNReal_continuous.tendsto _).comp hlim)
    have h₂ := ENNReal.tendsto_coe.2
      (((unitInterval.toNNReal_continuous.comp continuous_symm).tendsto _).comp hlim)
    rcases eq_or_ne k 2 with rfl | hk₂
    · simpa only [bernoulliMeasure_apply_singleton_left _ (two_ne_zero' ℤ), Function.comp_apply]
        using h₁
    rcases eq_or_ne k 0 with rfl | hk₀
    · simpa only [bernoulliMeasure_apply_singleton_right _ (two_ne_zero' ℤ), Function.comp_apply]
        using h₂
    have hk (q : I) : Ber((2 : ℤ), 0, q) {k} = 0 :=
      bernoulliMeasure_apply_of_notMem_of_notMem q (measurableSet_singleton k) hk₂.symm hk₀.symm
    simpa only [hk] using tendsto_const_nhds
  · simp [bernoulliMeasure_def, ae_add_measure_iff, Measure.ae_smul_measure]
  · -- The third absolute moment of row `j` is `2³ p j`, at most `2³`.
    have hp1 : (unitInterval.toNNReal (p j) : ℝ≥0∞) ≤ 1 := by exact_mod_cast (p j).property.2
    calc ∫⁻ k : ℤ, ‖(k : ℝ)‖ₑ ^ 3 ∂Ber((2 : ℤ), 0, p j)
        = unitInterval.toNNReal (p j) * ‖((2 : ℤ) : ℝ)‖ₑ ^ 3 := by
          rw [lintegral_bernoulliMeasure]
          simp [ENNReal.smul_def]
      _ ≤ 1 * ‖((2 : ℤ) : ℝ)‖ₑ ^ 3 := by gcongr
      _ = (‖((2 : ℤ) : ℝ)‖₊ ^ 3 : ℝ≥0) := by rw [one_mul, ENNReal.coe_pow, eNorm_eq_nnNorm]
  · rw [integral_bernoulliMeasure]
    simp only [hp, smul_eq_mul]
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
  have h := tendsto_sqrt_mul_convolutionPower_real_singleton_of_eq_mean (l := atTop)
    (N := fun j : ℕ ↦ 2 * j) (K := fun j ↦ 4 * j)
    (tendsto_atTop_mono (fun j ↦ (by lia : j ≤ 2 * j)) tendsto_id) (fun k ↦ tendsto_const_nhds) hν
    (.of_forall fun _ ↦ hν.ae_dvd_sub)
    (C := unitInterval.toNNReal half * ‖((3 : ℤ) : ℝ)‖₊ ^ 3 +
      unitInterval.toNNReal (σ half) * ‖((1 : ℤ) : ℝ)‖₊ ^ 3)
    (.of_forall fun _ ↦ (lintegral_bernoulliMeasure 3 1 _ _).trans_le
      (by simp [eNorm_eq_nnNorm, ENNReal.smul_def]))
    (.of_forall fun j ↦ ⟨j, by push_cast; ring⟩) (.of_forall fun j ↦ ?_)
  · have hvar : Var[fun k : ℤ ↦ (k : ℝ); Ber((3 : ℤ), 1, half)] = 1 := by
      rw [variance_bernoulliMeasure]
      norm_num [unitInterval.half]
    simpa [hvar] using h
  · rw [integral_bernoulliMeasure]
    simp [unitInterval.half]
    ring

end TauCeti.Examples.LocalLimitTriangularArray
