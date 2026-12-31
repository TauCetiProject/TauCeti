/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Empirical

/-!
# Checks for the convex and Lorenz orders of empirical laws

* `(1/2, 1/2) ≺ (1, 0)`, so the empirical law of `(1, 0)`, the two-point law on `{0, 1}`, is a
  mean-preserving spread of `δ_{1/2}`, the empirical law of `(1/2, 1/2)`
  (`empiricalFiniteMeasure_half_half`, `convexOrderLE_half_half_one_zero`).
* Negative control: `(1, 1)` and `(3, 0)` have different totals, so their empirical laws have
  different means and are not in the convex order (`not_convexOrderLE_one_one_three_zero`),
  although `(1, 1)` is weakly majorized by `(3, 0)`.
* Families of different sizes: the empirical law `δ₀` of the one-point family `(0)` is below the
  Rademacher law, the empirical law of `(1, -1)` (`convexOrderLE_zero_one_neg_one`).
* `(1/2, 1/2) ≺ (1, 0)` in the Lorenz order (`lorenzOrderLE_half_half_one_zero`). At `3/4` the
  Lorenz curve of the empirical law of `(1, 0)` is `1/2` (`lorenzCurve_one_zero`) and that of
  `(1/2, 1/2)` is `3/4` (`lorenzCurve_half_half`).
* The hypothesis of equal totals in `TauCeti.majorizes_iff_lorenzOrderLE` is needed: the empirical
  laws of `(1, 1)` and `(2, 2)` are in the Lorenz order, but `(1, 1)` is not majorized by `(2, 2)`
  (`lorenzOrderLE_one_one_two_two_and_not_majorizes`).
-/

public section

open MeasureTheory TauCeti.Probability

namespace TauCeti.Examples.EmpiricalConvexOrder

/-- The empirical law of `(1/2, 1/2)` is the Dirac mass at `1/2`. -/
theorem empiricalFiniteMeasure_half_half :
    (empiricalFiniteMeasure ![(1 / 2 : ℝ), 1 / 2] : Measure ℝ) = Measure.dirac (1 / 2) := by
  simp only [empiricalFiniteMeasure_toMeasure, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fintype.card_fin, ← add_smul]
  norm_num [ENNReal.inv_two_add_inv_two]

/-- `δ_{1/2}`, the empirical law of `(1/2, 1/2)`, is below the empirical law of `(1, 0)` in the
convex order, since `(1/2, 1/2) ≺ (1, 0)`. -/
theorem convexOrderLE_half_half_one_zero :
    ConvexOrderLE (empiricalFiniteMeasure ![(1 / 2 : ℝ), 1 / 2] : Measure ℝ)
      (empiricalFiniteMeasure ![(1 : ℝ), 0] : Measure ℝ) := by
  refine (majorizes_iff_convexOrderLE _ _).1 ?_
  convert majorizes_const_sum_div_card ![(1 : ℝ), 0] using 1
  ext i
  fin_cases i <;> norm_num

/-- Negative control: the empirical laws of `(1, 1)` and `(3, 0)` have the means `1` and `3/2`, so
they are not in the convex order. -/
theorem not_convexOrderLE_one_one_three_zero :
    ¬ ConvexOrderLE (empiricalFiniteMeasure ![(1 : ℝ), 1] : Measure ℝ)
      (empiricalFiniteMeasure ![(3 : ℝ), 0] : Measure ℝ) := by
  rw [← majorizes_iff_convexOrderLE, majorizes_iff]
  norm_num [Fin.sum_univ_two]

/-- Families of different sizes: `δ₀`, the empirical law of the one-point family `(0)`, is below
the Rademacher law, the empirical law of `(1, -1)`. -/
theorem convexOrderLE_zero_one_neg_one :
    ConvexOrderLE (empiricalFiniteMeasure ![(0 : ℝ)] : Measure ℝ)
      (empiricalFiniteMeasure ![(1 : ℝ), -1] : Measure ℝ) := by
  refine (convexOrderLE_empiricalFiniteMeasure_iff _ _).2 fun φ hφ ↦ ?_
  have h := hφ.2 (Set.mem_univ 1) (Set.mem_univ (-1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at h
  norm_num [Fin.sum_univ_two]
  linarith

/-- The empirical law of `(1/2, 1/2)` is below that of `(1, 0)` in the Lorenz order. -/
theorem lorenzOrderLE_half_half_one_zero :
    LorenzOrderLE (empiricalFiniteMeasure ![(1 / 2 : ℝ), 1 / 2] : Measure ℝ)
      (empiricalFiniteMeasure ![(1 : ℝ), 0] : Measure ℝ) :=
  (majorizes_iff_lorenzOrderLE _ _ (by norm_num) (by norm_num)).1 <|
    (majorizes_iff_convexOrderLE _ _).2 convexOrderLE_half_half_one_zero

/-- The Lorenz curve of the empirical law of `(1, 0)` is `1/2` at `3/4`: the poorer half holds
nothing, and the richer half holds everything. -/
theorem lorenzCurve_one_zero :
    lorenzCurve (empiricalFiniteMeasure ![(1 : ℝ), 0] : Measure ℝ) (3 / 4) = 1 / 2 := by
  have h : orderStatistic 1 ![(1 : ℝ), 0] = 1 := by
    simpa [Fin.univ_succ] using orderStatistic_last ![(1 : ℝ), 0]
  rw [lorenzCurve_empiricalFiniteMeasure_eq_add_div _ 1 (by norm_num), h]
  norm_num [Finset.sum_filter, Fin.sum_univ_two, orderStatistic_zero, Fin.univ_succ]

/-- At `3/4` the Lorenz curve of the empirical law of `(1/2, 1/2)`, a point mass, takes the diagonal
value `3/4`. -/
theorem lorenzCurve_half_half :
    lorenzCurve (empiricalFiniteMeasure ![(1 / 2 : ℝ), 1 / 2] : Measure ℝ) (3 / 4) = 3 / 4 := by
  rw [empiricalFiniteMeasure_half_half, lorenzCurve_dirac (by norm_num) (by norm_num)]

/-- Equal totals are needed in `TauCeti.majorizes_iff_lorenzOrderLE`: the empirical laws of
`(1, 1)` and `(2, 2)` differ by scale only and are in the Lorenz order, but the totals differ, so
`(1, 1)` is not majorized by `(2, 2)`. -/
theorem lorenzOrderLE_one_one_two_two_and_not_majorizes :
    LorenzOrderLE (empiricalFiniteMeasure ![(1 : ℝ), 1] : Measure ℝ)
        (empiricalFiniteMeasure ![(2 : ℝ), 2] : Measure ℝ) ∧
      ¬ Majorizes ![(1 : ℝ), 1] ![(2 : ℝ), 2] := by
  constructor
  · rw [lorenzOrderLE_empiricalFiniteMeasure_iff _ _ (by norm_num) (by norm_num)]
    refine (congrArg (Majorizes _) (funext fun i ↦ ?_)).mp (Majorizes.refl _)
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  · rw [majorizes_iff]
    norm_num [Fin.sum_univ_two]

end TauCeti.Examples.EmpiricalConvexOrder
