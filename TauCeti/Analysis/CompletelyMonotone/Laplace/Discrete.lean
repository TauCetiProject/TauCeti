/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Laplace transforms of measures supported on the natural numbers

For nonnegative coefficients, the Laplace transform evaluates their power series at
`exp (-t)`, and the mass function gives the inclusive partial sums.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The measure on `ℝ≥0` with weight `ENNReal.ofReal (a n)` at each natural number `n`.
Negative coefficients contribute zero mass. -/
noncomputable def powerSeriesMeasure (a : ℕ → ℝ) : Measure ℝ≥0 :=
  Measure.sum fun n ↦ ENNReal.ofReal (a n) • Measure.dirac (n : ℝ≥0)

/-- Express the coefficient measure as a sum of weighted Dirac masses. -/
theorem powerSeriesMeasure_def (a : ℕ → ℝ) :
    powerSeriesMeasure a = Measure.sum fun n ↦ ENNReal.ofReal (a n) • Measure.dirac (n : ℝ≥0) :=
  (rfl)

variable {a : ℕ → ℝ}

/-- For nonnegative coefficients, kernel integrability is convergence at `exp (-t)`. -/
theorem integrable_exp_neg_mul_powerSeriesMeasure_iff (ha : ∀ n, 0 ≤ a n) (t : ℝ) :
    Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) (powerSeriesMeasure a) ↔
      Summable fun n ↦ a n * exp (-t) ^ n := by
  rw [powerSeriesMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (ha _), Real.norm_eq_abs, abs_pow, abs_of_pos (exp_pos _),
    NNReal.coe_natCast, ← neg_mul, exp_mul_natCast]

/-- For nonnegative coefficients, the Laplace transform is the power series at `exp (-t)`,
with both sides zero in the divergent case. -/
theorem laplaceTransform_powerSeriesMeasure (ha : ∀ n, 0 ≤ a n) (t : ℝ) :
    laplaceTransform (powerSeriesMeasure a) t = ∑' n, a n * exp (-t) ^ n := by
  rw [laplaceTransform_apply, powerSeriesMeasure_def,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (ha _), smul_eq_mul, NNReal.coe_natCast, ← neg_mul,
    exp_mul_natCast]

/-- For nonnegative coefficients, the mass up to `y ≥ 0` is the sum through `⌊y⌋₊`. -/
theorem massFunction_powerSeriesMeasure (ha : ∀ n, 0 ≤ a n) {y : ℝ} (hy : 0 ≤ y) :
    massFunction (powerSeriesMeasure a) y = ∑ k ∈ Finset.range (⌊y⌋₊ + 1), a k := by
  have hmeas : MeasurableSet {p : ℝ≥0 | (p : ℝ) ≤ y} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [massFunction_def, ← integral_indicator_one hmeas, powerSeriesMeasure_def,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), sum_eq_tsum_indicator]
  refine tsum_congr fun n ↦ ?_
  simp [indicator_apply, Nat.le_floor_iff hy, ENNReal.toReal_ofReal (ha n)]

end TauCeti
