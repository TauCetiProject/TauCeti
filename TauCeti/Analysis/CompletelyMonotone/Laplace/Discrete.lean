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

For nonnegative coefficients `a n`, `TauCeti.powerSeriesMeasure a` is the measure
`∑ a n δₙ` on `ℝ≥0`. It lets us apply Karamata's theorem for Laplace transforms to
power series and their coefficients' partial sums.

* `TauCeti.integrable_exp_neg_mul_powerSeriesMeasure_iff` equates integrability of the
  Laplace kernel at `t` with convergence of the power series at `exp (-t)`.
* `TauCeti.laplaceTransform_powerSeriesMeasure` identifies the transform with the value
  of the series at `exp (-t)`.
* `TauCeti.massFunction_powerSeriesMeasure` identifies the mass up to `y ≥ 0` with the
  sum of the coefficients through `⌊y⌋₊`.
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

/-- The mass at a natural number is its coefficient truncated at zero. -/
@[simp] theorem powerSeriesMeasure_singleton (a : ℕ → ℝ) (n : ℕ) :
    powerSeriesMeasure a {(n : ℝ≥0)} = ENNReal.ofReal (a n) := by
  rw [powerSeriesMeasure_def, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm]

/-- The mass of a closed initial interval sums the weights through its endpoint. -/
theorem powerSeriesMeasure_Iic (a : ℕ → ℝ) (x : ℝ≥0) :
    powerSeriesMeasure a (Iic x) = ∑ n ∈ Finset.range (⌊(x : ℝ)⌋₊ + 1), ENNReal.ofReal (a n) := by
  rw [powerSeriesMeasure_def, Measure.sum_apply _ measurableSet_Iic, sum_eq_tsum_indicator]
  refine tsum_congr fun n ↦ ?_
  simp [indicator_apply, Nat.le_floor_iff x.coe_nonneg, ← NNReal.coe_natCast]

instance (a : ℕ → ℝ) : IsLocallyFiniteMeasure (powerSeriesMeasure a) := by
  refine (powerSeriesMeasure a).isLocallyFiniteMeasure_of_measure_Iic_lt_top fun x ↦ ?_
  rw [powerSeriesMeasure_Iic]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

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
  lift y to ℝ≥0 using hy
  rw [massFunction_coe, measureReal_def, powerSeriesMeasure_Iic,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (ha _)]

end TauCeti
