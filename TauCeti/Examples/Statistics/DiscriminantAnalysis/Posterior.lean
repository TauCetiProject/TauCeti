/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.DiscriminantAnalysis.Gaussian
public import TauCeti.Statistics.DiscriminantAnalysis.NaiveBayes

/-!
# Examples: posteriors of two-class models

Worked posteriors for Gaussian and binary naive Bayes classes, each with prior `1/2`, and
degenerate models for which no sigmoid of a score is a posterior.

* Two centred Gaussian classes on `ℝ` with variances `1` (`false`) and `4` (`true`): the
  posterior of `true` at `0` is `1/3`, not the `1/2` a score without its determinant term gives.
* Two Gaussian classes on `ℝ` with means `0` (`false`) and `2` (`true`) and variance `1`: the
  posterior of `true` is `σ(2x - 2)`, which is `1/2` at the midpoint `1`.
* One binary feature, `true` with probability `3/4` in class `true` and `1/4` in class `false`:
  the posterior of `true` is `3/4` where the feature is `true` and `1/4` where it is `false`.
* Two point-mass classes at `1` (`true`) and `0` (`false`) on `ℝ`: every posterior is `1` at `1`
  and `0` at `0`, values no sigmoid takes.
* Prior `1`: for a Gaussian `true` class the posterior is `1` almost everywhere.
* A zero variance on `ℝ` for class `true` against variance `1` for class `false`.
* One binary feature with parameters `1` or `0` in class `true` and `1/2` in class `false`.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning* (2006), §4.2.1–4.2.3.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Statistics.DiscriminantAnalysis
open scoped RealInnerProductSpace

namespace TauCeti.Examples.DiscriminantAnalysis

/-! ### Interior parameters -/

/-- For centred Gaussian classes on `ℝ` with variance `1` for `false` and `4` for `true` and
prior `1/2`, the quadratic score at `0` is `-log 2`, so the posterior of `true` there is `1/3`. -/
theorem sigmoid_qdaScore_half_one_four_zero :
    sigmoid (qdaScore unitInterval.half 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 4 0) = 1 / 3 := by
  have hdet : (4 : Matrix (Fin 1) (Fin 1) ℝ).det = 4 := by simp [Matrix.ofNat_apply]
  have hlog : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  rw [qdaScore_def, hdet]
  simp only [unitInterval.coe_half, sub_zero, inner_zero_left, zero_div, add_zero,
    Matrix.det_one, log_one, hlog]
  norm_num
  rw [show -log (2 : ℝ) = log (1 / 2) by rw [one_div, log_inv], sigmoid_log (by norm_num)]
  norm_num

/-- For Gaussian classes on `ℝ` with means `0` for `false` and `2` for `true`, variance `1` and
prior `1/2`, the posterior of `true` is `σ(2x - 2)`. -/
theorem isRegressionFunction_sigmoid_two_mul_sub_two :
    IsRegressionFunction
      (classModel unitInterval.half fun b ↦
        multivariateGaussian (cond b (EuclideanSpace.single 0 2) 0) (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun x ↦ sigmoid (2 * x 0 - 2)) := by
  refine (isRegressionFunction_sigmoid_linear unitInterval.half
    (by norm_num [unitInterval.coe_half]) (by norm_num [unitInterval.coe_half]) 0
    (EuclideanSpace.single 0 2) Matrix.PosDef.one).congr (ae_of_all _ fun x ↦ ?_)
    (continuous_sigmoid.comp (by fun_prop)).measurable
    (fun x ↦ ⟨sigmoid_nonneg _, sigmoid_le_one _⟩)
  simp [unitInterval.coe_half, EuclideanSpace.inner_single_left]
  norm_num
  ring

/-- The Bernoulli parameters `3/4` for `true` and `1/4` for `false` of one binary feature. -/
noncomputable def thetaQuarter : Bool → Fin 1 → unitInterval :=
  fun b _ ↦ cond b ⟨3 / 4, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩

/-- For one binary feature with parameters `3/4` for `true` and `1/4` for `false` and prior `1/2`,
the posterior of `true` is `3/4` where the feature is `true` and `1/4` where it is `false`. -/
theorem isRegressionFunction_naiveBayes_thetaQuarter :
    IsRegressionFunction
      (classModel unitInterval.half fun b ↦
        Measure.pi fun j ↦ bernoulliMeasure true false (thetaQuarter b j))
      (fun x ↦ if x 0 then 3 / 4 else 1 / 4) := by
  convert isRegressionFunction_sigmoid_naiveBayes unitInterval.half
    (by norm_num [unitInterval.coe_half]) (by norm_num [unitInterval.coe_half]) thetaQuarter
    (by intro b j; cases b <;> norm_num [thetaQuarter])
    (by intro b j; cases b <;> norm_num [thetaQuarter]) using 1
  funext x
  simp only [Fin.sum_univ_one, thetaQuarter, Bool.cond_true, Bool.cond_false,
    unitInterval.coe_half]
  cases x 0
  · norm_num
    rw [sigmoid_log (by norm_num)]
    norm_num
  · norm_num
    rw [← log_mul (by norm_num) (by norm_num), sigmoid_log (by norm_num)]
    norm_num

/-! ### Degenerate models -/

/-- For two point-mass classes, every posterior probability of `true` is `1` at the point of the
`true` class and `0` at the point of the `false` class. -/
theorem eq_one_and_eq_zero_of_isRegressionFunction_classModel_dirac {η : ℝ → ℝ}
    (hη : IsRegressionFunction
      (classModel unitInterval.half fun b ↦ Measure.dirac (cond b 1 0)) η) :
    η 1 = 1 ∧ η 0 = 0 := by
  have hhalf : (unitInterval.toNNReal unitInterval.half : ENNReal) ≠ 0 := by
    simp [← NNReal.coe_eq_zero, unitInterval.coe_half]
  have hhalf' : (unitInterval.toNNReal (unitInterval.symm unitInterval.half) : ENNReal) ≠ 0 := by
    simpa [unitInterval.symm_half] using hhalf
  obtain ⟨x, hx, h₁⟩ := hη.exists_mem_eq_one (measurableSet_singleton (1 : ℝ))
    (by simp [hhalf]) (by simp)
  obtain ⟨y, hy, h₀⟩ := hη.exists_mem_eq_zero (measurableSet_singleton (0 : ℝ))
    (by simp [hhalf']) (by simp)
  rw [Set.mem_singleton_iff] at hx hy
  exact ⟨hx ▸ h₁, hy ▸ h₀⟩

/-- No sigmoid of a score is a posterior probability of `true` for two point-mass classes. -/
theorem not_isRegressionFunction_sigmoid_classModel_dirac (s : ℝ → ℝ) :
    ¬ IsRegressionFunction (classModel unitInterval.half fun b ↦ Measure.dirac (cond b 1 0))
      (fun x ↦ sigmoid (s x)) := fun h ↦
  (sigmoid_lt_one (s 1)).ne (eq_one_and_eq_zero_of_isRegressionFunction_classModel_dirac h).1

/-- With prior `1` on a Gaussian `true` class, no sigmoid of a score is a posterior. -/
theorem not_isRegressionFunction_sigmoid_gaussian_prior_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ₀ μ₁ : EuclideanSpace ℝ ι) (S₀ S₁ : Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι → ℝ) :
    ¬ IsRegressionFunction
      (classModel 1 fun b ↦ multivariateGaussian (cond b μ₁ μ₀) (cond b S₁ S₀))
      (fun x ↦ sigmoid (s x)) :=
  not_isRegressionFunction_sigmoid_classModel_one (IsProbabilityMeasure.ne_zero _) s

/-- In one dimension, with the zero covariance for the `true` class and the identity for the
`false` class, no sigmoid of a score is a posterior for an interior prior. -/
theorem not_isRegressionFunction_sigmoid_gaussian_zero_covariance {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (μ₀ μ₁ : EuclideanSpace ℝ (Fin 1))
    (s : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ¬ IsRegressionFunction
      (classModel p fun b ↦ multivariateGaussian (cond b μ₁ μ₀) (cond b 0 1))
      (fun x ↦ sigmoid (s x)) := by
  intro h
  have h₀ : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef :=
    (posDef_iff_posDef_of_isRegressionFunction_sigmoid hp₀ hp₁ h).mp Matrix.PosDef.one
  exact h₀.det_pos.ne' (by simp)

/-- The Bernoulli parameters `1` for `true` and `1/2` for `false` of one binary feature. -/
noncomputable def thetaOneHalf : Bool → Fin 1 → unitInterval :=
  fun b _ ↦ cond b 1 unitInterval.half

/-- The Bernoulli parameters `0` for `true` and `1/2` for `false` of one binary feature. -/
noncomputable def thetaZeroHalf : Bool → Fin 1 → unitInterval :=
  fun b _ ↦ cond b 0 unitInterval.half

/-- With one binary feature that is always `true` in the `true` class and `true` with probability
`1/2` in the `false` class, no sigmoid of a score is a posterior for an interior prior. -/
theorem not_isRegressionFunction_sigmoid_naiveBayes_thetaOneHalf {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (s : (Fin 1 → Bool) → ℝ) :
    ¬ IsRegressionFunction
      (classModel p fun b ↦ Measure.pi fun j ↦ bernoulliMeasure true false (thetaOneHalf b j))
      (fun x ↦ sigmoid (s x)) := by
  intro h
  have hθ := (eq_zero_iff_and_eq_one_iff_of_isRegressionFunction_sigmoid_naiveBayes
    hp₀ hp₁ h 0).2.mp rfl
  have hθ' := congrArg (fun t : unitInterval ↦ (t : ℝ)) hθ
  norm_num [thetaOneHalf, unitInterval.coe_half] at hθ'

/-- With one binary feature that is never `true` in the `true` class and `true` with probability
`1/2` in the `false` class, no sigmoid of a score is a posterior for an interior prior. -/
theorem not_isRegressionFunction_sigmoid_naiveBayes_thetaZeroHalf {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (s : (Fin 1 → Bool) → ℝ) :
    ¬ IsRegressionFunction
      (classModel p fun b ↦ Measure.pi fun j ↦ bernoulliMeasure true false (thetaZeroHalf b j))
      (fun x ↦ sigmoid (s x)) := by
  intro h
  have hθ := (eq_zero_iff_and_eq_one_iff_of_isRegressionFunction_sigmoid_naiveBayes
    hp₀ hp₁ h 0).1.mp rfl
  have hθ' := congrArg (fun t : unitInterval ↦ (t : ℝ)) hθ
  norm_num [thetaZeroHalf, unitInterval.coe_half] at hθ'

end TauCeti.Examples.DiscriminantAnalysis
