/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.DiscriminantAnalysis.BayesRule
import Mathlib.Tactic.NormNum

/-!
# Examples: Bayes rules of Gaussian discriminant analysis

Two worked instances of the Bayes rules in `TauCeti.Statistics.DiscriminantAnalysis.BayesRule`.

* *Linear, in the plane.* The classes `N((0, 0), I)` (label `false`) and `N((2, 0), I)`
  (label `true`) with prior `1/2` have the weight vector `S⁻¹ (μ₁ - μ₀) = (2, 0)` and the offset
  `w₀ = -2`, so the posterior of `true` is `σ (2 x₀ - 2)`, which is `1/2` at the midpoint
  `(1, 0)` of the means. The optimal classifier predicts `true` exactly on the half-plane
  `x₀ ≥ 1`.
* *Quadratic, on the line.* The classes `N(0, 1)` (label `false`) and `N(0, 4)` (label `true`)
  with prior `1/2` have the quadratic score `-log 2 + 3 x² / 8`. The optimal classifier predicts
  the wide class exactly where `|x| ≥ √((8 / 3) log 2)`: on two half-lines, not on one.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning* (2006), §4.2.1, pp. 198–199.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Statistics.DiscriminantAnalysis
open scoped RealInnerProductSpace

namespace TauCeti.Examples.DiscriminantAnalysis

/-! ### Linear discriminant analysis in the plane -/

/-- The mean `(2, 0)` of the class `true` in the plane. -/
def planeMean : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]

/-- Two Gaussian classes in the plane with identity covariance, the class `false` centred at the
origin and the class `true` at `(2, 0)`, each with prior `1/2`. -/
abbrev planeModel : Measure (EuclideanSpace ℝ (Fin 2) × Bool) :=
  classModel unitInterval.half fun b ↦ multivariateGaussian (cond b planeMean 0) 1

/-- The weight vector `S⁻¹ (μ₁ - μ₀)` of the plane model is `(2, 0)`. -/
theorem planeModel_weight :
    (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (planeMean - 0) = !₂[2, 0] := by
  simp [planeMean]

/-- The offset `log (p / (1 - p)) - (⟪μ₁, S⁻¹ μ₁⟫ - ⟪μ₀, S⁻¹ μ₀⟫) / 2` of the plane model
is `-2`. -/
theorem planeModel_offset :
    log ((unitInterval.half : ℝ) / (1 - unitInterval.half)) -
      (⟪planeMean, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin planeMean⟫ -
        ⟪(0 : EuclideanSpace ℝ (Fin 2)), (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin 0⟫) / 2 =
      -2 := by
  simp [planeMean, unitInterval.coe_half, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

/-- The posterior probability of `true` in the plane model is `σ (2 x₀ - 2)`. -/
theorem isRegressionFunction_planeModel :
    IsRegressionFunction planeModel fun x ↦ sigmoid (2 * x 0 - 2) := by
  convert isRegressionFunction_sigmoid_linear unitInterval.half
    (by norm_num [unitInterval.coe_half]) (by norm_num [unitInterval.coe_half]) 0 planeMean
    Matrix.PosDef.one using 2 with x
  rw [planeModel_offset, planeModel_weight]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm, sub_eq_add_neg]

/-- At the midpoint `(1, 0)` of the two means the posterior of `true` is `1/2`. -/
theorem sigmoid_planeModel_midpoint :
    sigmoid (2 * (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 - 2) = 1 / 2 := by
  norm_num [sigmoid_zero]

/-- The plug-in rule of the posterior of the plane model is the half-plane `x₀ ≥ 1`. -/
theorem bayesClassifier_planeModel :
    bayesClassifier (fun x : EuclideanSpace ℝ (Fin 2) ↦ sigmoid (2 * x 0 - 2)) =
      fun x ↦ decide (1 ≤ x 0) := by
  rw [bayesClassifier_sigmoid]
  funext x
  simp only [decide_eq_decide]
  constructor <;> intro h <;> linarith

/-- **The Bayes rule of the plane model is a half-plane.** Predicting `true` exactly where
`x₀ ≥ 1` has the least classification error among all classifiers of the plane model. -/
theorem classificationError_planeModel_le (g : EuclideanSpace ℝ (Fin 2) → Bool) :
    classificationError planeModel (fun x ↦ decide (1 ≤ x 0)) ≤
      classificationError planeModel g := by
  rw [← bayesClassifier_planeModel]
  exact classificationError_bayesClassifier_le isRegressionFunction_planeModel g

/-! ### Quadratic discriminant analysis on the line -/

/-- Two centred Gaussian classes on the line, the class `false` with variance `1` and the class
`true` with variance `4`, each with prior `1/2`. -/
abbrev lineModel : Measure (EuclideanSpace ℝ (Fin 1) × Bool) :=
  classModel unitInterval.half fun b ↦
    multivariateGaussian (cond b 0 0) (cond b (4 : Matrix (Fin 1) (Fin 1) ℝ) 1)

/-- The quadratic score of the line model is `-log 2 + 3 x² / 8`. The term `-log 2` comes from
the determinants: without it the posterior at `0` would be `1/2`. -/
theorem qdaScore_lineModel (x : EuclideanSpace ℝ (Fin 1)) :
    qdaScore unitInterval.half 0 0 1 4 x = -log 2 + 3 * x 0 ^ 2 / 8 := by
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  simp [qdaScore_def, PiLp.inner_apply, Matrix.ofNat_apply, Matrix.mulVec_diagonal,
    unitInterval.coe_half, EuclideanSpace.real_norm_sq_eq, h4]
  norm_num
  ring

/-- The Bayes rule of the line model predicts the wide class `true` exactly where
`|x| ≥ √((8 / 3) log 2)`. -/
theorem classificationError_lineModel_le (g : EuclideanSpace ℝ (Fin 1) → Bool) :
    classificationError lineModel (fun x ↦ decide (√(8 / 3 * log 2) ≤ |x 0|)) ≤
      classificationError lineModel g := by
  have hrule : (fun x : EuclideanSpace ℝ (Fin 1) ↦ decide (√(8 / 3 * log 2) ≤ |x 0|)) =
      fun x ↦ decide (0 ≤ qdaScore unitInterval.half 0 0 1 4 x) := by
    funext x
    rw [qdaScore_lineModel, decide_eq_decide, ← sqrt_sq_eq_abs, sqrt_le_sqrt_iff (sq_nonneg _)]
    constructor <;> intro h <;> linarith
  rw [hrule]
  exact classificationError_decide_qdaScore_le unitInterval.half
    (by norm_num [unitInterval.coe_half]) (by norm_num [unitInterval.coe_half]) 0 0
    Matrix.PosDef.one (Matrix.PosDef.ofNat 4) g

end TauCeti.Examples.DiscriminantAnalysis
