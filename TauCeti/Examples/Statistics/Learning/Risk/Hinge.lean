/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.Hinge
public import Mathlib.Probability.UniformOn

/-!
# Examples: the hinge loss and the sign classifier

Exact checks of the pointwise facts behind the comparison of the hinge and misclassification
risks, `TauCeti.ofReal_classificationError_signClassifier_sub_le`, and of the role of ties.

* On the grid `η ∈ {0, 1/8, …, 1}`, `u ∈ {-3, -11/4, …, 3}`, the conditional hinge risk
  `C(η, u) = η max(0, 1 - u) + (1 - η) max(0, 1 + u)` satisfies
  `|2η - 1| · 1{decide (0 < u) ≠ decide (1/2 ≤ η)} ≤ C(η, u) - 2 min(η, 1 - η)`, including at
  `u = 0`. Its least value on the grid is `2 min(η, 1 - η)`, attained at
  `u = labelSign (decide (1/2 ≤ η))`.
* The pointwise inequality is sharp: at `η = 3/4` and `u = 0` both sides are `1/2`.
* Ties must not count as errors. For a law whose label is a fair coin independent of the
  feature, so that `η ≡ 1/2`, the score `h ≡ 0` has excess hinge risk `0`. The error mass with
  ties counted as errors, the mass of `{y h(x) ≤ 0}`, exceeds the Bayes risk by `1/2`, so the
  comparison fails for it; the sign classifier of `h`, which predicts `false` at a tie, has
  excess misclassification risk `0`.

## References

* P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*,
  J. Amer. Statist. Assoc. 101 (2006), 138–156; in the preprint numbering, Theorem 3(1), p. 12,
  the hinge loss of Example 4, pp. 19–20, and the convention `sign(0) = -1`, p. 7.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Examples.HingeCalibration

/-! ### The pointwise comparison on a grid -/

/-- **The pointwise comparison on a grid.** For `η = i/8` with `i ≤ 8` and `u = -3 + j/4` with
`j ≤ 24`, a score of the wrong sign pays `|2η - 1|` of excess conditional hinge risk:
`|2η - 1| · 1{decide (0 < u) ≠ decide (1/2 ≤ η)} ≤ C(η, u) - 2 min(η, 1 - η)`. -/
theorem ite_le_condSurrogateRisk_hingeLoss_sub_grid (i : Fin 9) (j : Fin 25) :
    (if decide (0 < -3 + (j : ℝ) / 4) ≠ decide (1 / 2 ≤ (i : ℝ) / 8) then
        |2 * ((i : ℝ) / 8) - 1| else 0) ≤
      condSurrogateRisk hingeLoss ((i : ℝ) / 8) (-3 + (j : ℝ) / 4) -
        2 * min ((i : ℝ) / 8) (1 - (i : ℝ) / 8) := by
  rw [condSurrogateRisk_hingeLoss]
  fin_cases i <;> fin_cases j <;> norm_num [abs_of_nonneg, abs_of_nonpos, max_def, min_def]

/-- On the grid of `ite_le_condSurrogateRisk_hingeLoss_sub_grid`, the conditional hinge risk is at
least `2 min(η, 1 - η)`. -/
private theorem two_mul_min_le_condSurrogateRisk_hingeLoss_grid (i : Fin 9) (j : Fin 25) :
    2 * min ((i : ℝ) / 8) (1 - (i : ℝ) / 8) ≤
      condSurrogateRisk hingeLoss ((i : ℝ) / 8) (-3 + (j : ℝ) / 4) := by
  have h := ite_le_condSurrogateRisk_hingeLoss_sub_grid i j
  have h0 : (0 : ℝ) ≤ if decide (0 < -3 + (j : ℝ) / 4) ≠ decide (1 / 2 ≤ (i : ℝ) / 8) then
      |2 * ((i : ℝ) / 8) - 1| else 0 := by
    split <;> positivity
  linarith

/-- The score `labelSign (decide (1/2 ≤ η))` lies on the grid `u = -3 + j/4`, at `j = 16` or
`j = 8`. -/
private theorem exists_labelSign_eq_grid (η : ℝ) :
    ∃ j : Fin 25, -3 + (j : ℝ) / 4 = labelSign (decide (1 / 2 ≤ η)) := by
  by_cases h : 1 / 2 ≤ η
  · exact ⟨16, by norm_num [h, labelSign_true]⟩
  · exact ⟨8, by norm_num [h, labelSign_false]⟩

/-- At `η = i/8`, the conditional hinge risk of the score `labelSign (decide (1/2 ≤ η))` is
`2 min(η, 1 - η)`. -/
theorem condSurrogateRisk_hingeLoss_labelSign_grid (i : Fin 9) :
    condSurrogateRisk hingeLoss ((i : ℝ) / 8) (labelSign (decide (1 / 2 ≤ (i : ℝ) / 8))) =
      2 * min ((i : ℝ) / 8) (1 - (i : ℝ) / 8) := by
  rw [condSurrogateRisk_hingeLoss]
  fin_cases i <;> norm_num [labelSign_true, labelSign_false, max_def, min_def]

/-- **The least conditional hinge risk on the grid.** For `η = i/8`, the least value of
`C(η, u)` over the scores `u = -3 + j/4` is `2 min(η, 1 - η)`. -/
theorem isLeast_condSurrogateRisk_hingeLoss_grid (i : Fin 9) :
    IsLeast (range fun j : Fin 25 ↦ condSurrogateRisk hingeLoss ((i : ℝ) / 8) (-3 + (j : ℝ) / 4))
      (2 * min ((i : ℝ) / 8) (1 - (i : ℝ) / 8)) := by
  obtain ⟨j, hj⟩ := exists_labelSign_eq_grid ((i : ℝ) / 8)
  refine ⟨⟨j, ?_⟩, ?_⟩
  · simp only [hj, condSurrogateRisk_hingeLoss_labelSign_grid]
  · rintro _ ⟨j', rfl⟩
    exact two_mul_min_le_condSurrogateRisk_hingeLoss_grid i j'

/-- **Sharpness.** At `η = 3/4` and `u = 0` both sides of the pointwise comparison are `1/2`: the
excess conditional hinge risk `C(3/4, 0) - 2 min(3/4, 1/4) = 1 - 1/2` equals `|2 · 3/4 - 1|`. -/
theorem condSurrogateRisk_hingeLoss_sub_sharp :
    (if decide ((0 : ℝ) < 0) ≠ decide ((1 : ℝ) / 2 ≤ 3 / 4) then |2 * (3 / 4 : ℝ) - 1| else 0) =
        1 / 2 ∧
      condSurrogateRisk hingeLoss (3 / 4) 0 - 2 * min (3 / 4 : ℝ) (1 - 3 / 4) = 1 / 2 := by
  rw [condSurrogateRisk_hingeLoss]
  norm_num [abs_of_pos, min_def]

/-! ### Ties: a fair coin -/

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The law of a feature drawn from `μ` and an independent label drawn from the fair coin
`uniformOn univ` on `Bool`. -/
noncomputable abbrev coinLaw : Measure (X × Bool) := μ ⊗ₘ Kernel.const X (uniformOn univ)

/-- The fair coin gives the label `true` probability `1/2`. -/
theorem uniformOn_univ_real_true : (uniformOn univ : Measure Bool).real {true} = 1 / 2 := by
  rw [measureReal_def, uniformOn_univ]
  simp

/-- Under the fair-coin law, the constant `1/2` is a regression function. -/
theorem isRegressionFunction_coinLaw :
    IsRegressionFunction (coinLaw μ) (fun _ : X ↦ (1 / 2 : ℝ)) := by
  have h := Measure.isRegressionFunction_compProd μ (Kernel.const X (uniformOn univ))
  simpa only [Kernel.const_apply, uniformOn_univ_real_true] using h

/-- The feature marginal of the fair-coin law is `μ`. -/
theorem map_fst_coinLaw : (coinLaw μ).map Prod.fst = μ := by
  rw [← Measure.fst, Measure.fst_compProd]

/-- Under the fair-coin law the Bayes risk is `1/2`. -/
theorem classificationError_bayesClassifier_coinLaw :
    classificationError (coinLaw μ) (bayesClassifier fun _ : X ↦ (1 / 2 : ℝ)) = 1 / 2 := by
  rw [classificationError_bayesClassifier (isRegressionFunction_coinLaw μ), map_fst_coinLaw]
  norm_num

/-- Under the fair-coin law the zero score has hinge risk `1`, the hinge loss of a tie. -/
theorem surrogateRisk_hingeLoss_zero_coinLaw :
    surrogateRisk (coinLaw μ) hingeLoss 0 = 1 := by
  simp only [surrogateRisk_def, Pi.zero_apply, mul_zero, neg_zero, hingeLoss_def, add_zero,
    max_eq_right zero_le_one, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]

/-- Under the fair-coin law the zero score has excess hinge risk `0`. -/
theorem surrogateRisk_hingeLoss_zero_sub_coinLaw :
    surrogateRisk (coinLaw μ) hingeLoss 0 -
        ENNReal.ofReal (2 * classificationError (coinLaw μ)
          (bayesClassifier fun _ : X ↦ (1 / 2 : ℝ))) = 0 := by
  rw [surrogateRisk_hingeLoss_zero_coinLaw, classificationError_bayesClassifier_coinLaw]
  norm_num

/-- Under the fair-coin law, counting ties as errors, the zero score errs on every draw: the mass
of `{y h(x) ≤ 0}` for `h = 0` exceeds the Bayes risk by `1/2`. -/
theorem measureReal_labelSign_mul_zero_nonpos_sub_coinLaw :
    (coinLaw μ).real {z | labelSign z.2 * (0 : X → ℝ) z.1 ≤ 0} -
        classificationError (coinLaw μ) (bayesClassifier fun _ : X ↦ (1 / 2 : ℝ)) = 1 / 2 := by
  rw [classificationError_bayesClassifier_coinLaw]
  simp only [Pi.zero_apply, mul_zero, le_refl, ofPred_true, probReal_univ]
  norm_num

/-- **Ties must not count as errors.** Under the fair-coin law the zero score has excess hinge
risk `0`, while its excess error with ties counted as errors is `1/2`: the comparison of
`TauCeti.ofReal_classificationError_signClassifier_sub_le` fails for that error. -/
theorem not_ofReal_measureReal_labelSign_mul_zero_nonpos_sub_le_coinLaw :
    ¬ ENNReal.ofReal ((coinLaw μ).real {z | labelSign z.2 * (0 : X → ℝ) z.1 ≤ 0} -
        classificationError (coinLaw μ) (bayesClassifier fun _ : X ↦ (1 / 2 : ℝ))) ≤
      surrogateRisk (coinLaw μ) hingeLoss 0 -
        ENNReal.ofReal (2 * classificationError (coinLaw μ)
          (bayesClassifier fun _ : X ↦ (1 / 2 : ℝ))) := by
  rw [measureReal_labelSign_mul_zero_nonpos_sub_coinLaw, surrogateRisk_hingeLoss_zero_sub_coinLaw]
  norm_num

/-- Under the fair-coin law the sign classifier of the zero score, which predicts `false` at the
tie, errs exactly on the label `true`, with probability `1/2`. -/
theorem classificationError_signClassifier_zero_coinLaw :
    classificationError (coinLaw μ) (signClassifier (0 : X → ℝ)) = 1 / 2 := by
  have hset : {z : X × Bool | signClassifier (0 : X → ℝ) z.1 ≠ z.2} = univ ×ˢ {true} := by
    ext ⟨x, b⟩
    cases b <;> simp [signClassifier_apply]
  rw [classificationError_def, hset,
    (isRegressionFunction_coinLaw μ).measureReal_prod_true MeasurableSet.univ,
    Measure.restrict_univ, map_fst_coinLaw]
  norm_num

/-- **The sign classifier at a tie.** Under the fair-coin law the sign classifier of the zero score
has excess misclassification risk `0`, the excess hinge risk of the zero score, so the comparison
`TauCeti.ofReal_classificationError_signClassifier_sub_le` holds there with equality. -/
theorem classificationError_signClassifier_zero_sub_coinLaw :
    classificationError (coinLaw μ) (signClassifier (0 : X → ℝ)) -
        classificationError (coinLaw μ) (bayesClassifier fun _ : X ↦ (1 / 2 : ℝ)) = 0 := by
  rw [classificationError_signClassifier_zero_coinLaw, classificationError_bayesClassifier_coinLaw,
    sub_self]

end TauCeti.Examples.HingeCalibration
