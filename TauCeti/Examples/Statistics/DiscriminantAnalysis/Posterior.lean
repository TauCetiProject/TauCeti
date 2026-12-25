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
  sigmoid of the quadratic score is `1/3` at `0`, not the `1/2` a score without its determinant
  term gives. By `isRegressionFunction_sigmoid_qdaScore` that sigmoid is a posterior of `true`.
* Two Gaussian classes on `ℝ` with means `0` (`false`) and `2` (`true`) and variance `1`: the
  posterior of `true` is `σ(2x - 2)`, which is `1/2` at the midpoint `1`.
* One binary feature, `true` with probability `3/4` in class `true` and `1/4` in class `false`:
  the posterior of `true` is `3/4` where the feature is `true` and `1/4` where it is `false`.
* Point masses at `1` (`true`) and `0` (`false`) on `ℝ` with prior `1/2`: every posterior is `1`
  at `1` and `0` at `0`, values no sigmoid takes.
* Two Gaussian classes with prior `1` on `true`.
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
prior `1/2`, the quadratic score at `0` is `log (1/2)`, so its sigmoid there is `1/3`. The
sigmoid of this score is a posterior of `true` by `isRegressionFunction_sigmoid_qdaScore`. -/
theorem sigmoid_qdaScore_half_one_four_zero :
    sigmoid (qdaScore unitInterval.half 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 4 0) = 1 / 3 := by
  have hdet : (4 : Matrix (Fin 1) (Fin 1) ℝ).det = 4 := by simp [Matrix.ofNat_apply]
  have hlog : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  have hprior : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hscore :
      qdaScore unitInterval.half 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 4 0 = log (1 / 2) := by
    rw [qdaScore_def, hdet, unitInterval.coe_half, hprior, hlog, one_div, log_inv]
    simp only [sub_zero, inner_zero_left, zero_div, add_zero, Matrix.det_one, log_one]
    ring
  rw [hscore, sigmoid_log (by norm_num)]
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
  have hprior : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hscore :
      ⟪(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (EuclideanSpace.single 0 2 - 0), x⟫ +
      (log ((unitInterval.half : ℝ) / (1 - unitInterval.half)) -
        (⟪EuclideanSpace.single 0 2, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin
            (EuclideanSpace.single 0 2)⟫ -
          ⟪0, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin 0⟫) / 2) = 2 * x 0 - 2 := by
    simp only [unitInterval.coe_half, hprior, log_one, inv_one, Matrix.toLpLin_one,
      LinearMap.id_apply, sub_zero, inner_zero_left, EuclideanSpace.inner_single_left,
      PiLp.single_apply, ite_true, conj_trivial]
    ring
  exact congrArg sigmoid hscore

/-- For one binary feature with parameters `3/4` for `true` and `1/4` for `false` and prior `1/2`,
the posterior of `true` is `3/4` where the feature is `true` and `1/4` where it is `false`. -/
theorem isRegressionFunction_naiveBayes_three_quarters_one_quarter :
    IsRegressionFunction
      (classModel unitInterval.half fun b ↦
        Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure true false
          (cond b ⟨3 / 4, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩))
      (fun x ↦ if x 0 then 3 / 4 else 1 / 4) := by
  convert isRegressionFunction_sigmoid_naiveBayes unitInterval.half
    (by norm_num [unitInterval.coe_half]) (by norm_num [unitInterval.coe_half])
    (fun b _ ↦ cond b ⟨3 / 4, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩)
    (by intro b _; cases b <;> norm_num) (by intro b _; cases b <;> norm_num) using 1
  funext x
  simp only [Fin.sum_univ_one, Bool.cond_true, Bool.cond_false, unitInterval.coe_half]
  -- the weight is `log 9`, the prior log odds vanish and the intercept is `log (1 / 3)`
  have hweight : (3 / 4 : ℝ) * (1 - 1 / 4) / (1 / 4 * (1 - 3 / 4)) = 9 := by norm_num
  have hprior : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hintercept : (1 - 3 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 := by norm_num
  rw [hweight, hprior, hintercept, log_one, zero_add]
  cases x 0
  · have hscore : (if false = true then log (9 : ℝ) else 0) + log (1 / 3) = log (1 / 3) := by
      rw [ite_eq_right Bool.false_ne_true, zero_add]
    rw [hscore, sigmoid_log (by norm_num)]
    norm_num
  · have hscore : (if true = true then log (9 : ℝ) else 0) + log (1 / 3) = log 3 := by
      rw [ite_eq_left rfl, ← log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hscore, sigmoid_log (by norm_num)]
    norm_num

/-! ### Degenerate models -/

/-- For the point masses at `1` (`true`) and `0` (`false`) on `ℝ` with prior `1/2`, every posterior
probability of `true` is `1` at `1` and `0` at `0`. -/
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

/-- For the point masses at `1` (`true`) and `0` (`false`) on `ℝ` with prior `1/2`, no sigmoid of a
score is a posterior probability of `true`. -/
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
  not_isRegressionFunction_classModel_one_of_ne_one (IsProbabilityMeasure.ne_zero _)
    fun x ↦ (sigmoid_lt_one (s x)).ne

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
    (posDef_iff_posDef_of_isRegressionFunction hp₀ hp₁ h (fun x ↦ (sigmoid_pos (s x)).ne')
      fun x ↦ (sigmoid_lt_one (s x)).ne).mp Matrix.PosDef.one
  exact h₀.det_pos.ne' (by simp)

/-- With one binary feature that is always `true` in the `true` class and `true` with probability
`1/2` in the `false` class, no sigmoid of a score is a posterior for an interior prior. -/
theorem not_isRegressionFunction_sigmoid_naiveBayes_one_half {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (s : (Fin 1 → Bool) → ℝ) :
    ¬ IsRegressionFunction
      (classModel p fun b ↦ Measure.pi fun _ : Fin 1 ↦
        bernoulliMeasure true false (cond b 1 unitInterval.half))
      (fun x ↦ sigmoid (s x)) := by
  intro h
  have hθ : unitInterval.half = 1 :=
    (eq_zero_iff_and_eq_one_iff_of_isRegressionFunction_naiveBayes
      (θ := fun b _ ↦ cond b 1 unitInterval.half) hp₀ hp₁ h
      (fun x ↦ (sigmoid_pos (s x)).ne') (fun x ↦ (sigmoid_lt_one (s x)).ne) 0).2.mp rfl
  have hθ' := congrArg (fun t : unitInterval ↦ (t : ℝ)) hθ
  norm_num [unitInterval.coe_half] at hθ'

/-- With one binary feature that is never `true` in the `true` class and `true` with probability
`1/2` in the `false` class, no sigmoid of a score is a posterior for an interior prior. -/
theorem not_isRegressionFunction_sigmoid_naiveBayes_zero_half {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (s : (Fin 1 → Bool) → ℝ) :
    ¬ IsRegressionFunction
      (classModel p fun b ↦ Measure.pi fun _ : Fin 1 ↦
        bernoulliMeasure true false (cond b 0 unitInterval.half))
      (fun x ↦ sigmoid (s x)) := by
  intro h
  have hθ : unitInterval.half = 0 :=
    (eq_zero_iff_and_eq_one_iff_of_isRegressionFunction_naiveBayes
      (θ := fun b _ ↦ cond b 0 unitInterval.half) hp₀ hp₁ h
      (fun x ↦ (sigmoid_pos (s x)).ne') (fun x ↦ (sigmoid_lt_one (s x)).ne) 0).1.mp rfl
  have hθ' := congrArg (fun t : unitInterval ↦ (t : ℝ)) hθ
  norm_num [unitInterval.coe_half] at hθ'

end TauCeti.Examples.DiscriminantAnalysis
