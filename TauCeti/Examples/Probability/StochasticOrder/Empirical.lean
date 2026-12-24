/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Empirical

/-!
# Checks for the convex order of empirical laws

* `(1/2, 1/2) ≺ (1, 0)`, so the empirical law of `(1, 0)`, the two-point law on `{0, 1}`, is a
  mean-preserving spread of `δ_{1/2}`, the empirical law of `(1/2, 1/2)`
  (`empiricalFiniteMeasure_half_half`, `convexOrderLE_half_half_one_zero`).
* Negative control: `(1, 1)` and `(3, 0)` have different totals, so their empirical laws have
  different means and are not in the convex order (`not_convexOrderLE_one_one_three_zero`),
  although `(1, 1)` is weakly majorized by `(3, 0)`.
* Families of different sizes: the empirical law `δ₀` of the one-point family `(0)` is below the
  Rademacher law, the empirical law of `(1, -1)` (`convexOrderLE_zero_one_neg_one`).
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

end TauCeti.Examples.EmpiricalConvexOrder
