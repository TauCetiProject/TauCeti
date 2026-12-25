/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Measure.Doubling
-- `TauCeti.MeasureTheory.Integral.Average` is imported privately: it supplies
-- `TauCeti.rpow_setLAverage_le_mul_rpow_setLAverage_of_subset`, used only in proofs.
import TauCeti.MeasureTheory.Integral.Average

/-!
# Ball-average comparison for doubling measures

For a doubling measure `μ` with constant `D` (`TauCeti.IsDoubling`), enlarging an open ball
`B = B(y, r)` by a dyadic factor `2 ^ k` increases its measure by at most `D ^ k`. Consequently,
the average of any function `g : X → ℝ≥0∞` over `B` is at most `D ^ k` times the average over
`B(y, 2 ^ k * r)` of the truncation `1_B g`.

## Main results

* `TauCeti.IsDoubling.setLAverage_ball_le_mul_setLAverage_indicator`: the average of `g` over
  `B(y, r)` is at most `D ^ k` times the average of `1_{B(y, r)} g` over `B(y, 2 ^ k * r)`.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- For a doubling measure with constant `D` and every `k : ℕ`, the average of `g` over a ball
`B = B(y, r)` is at most `D ^ k` times the average over `B(y, 2 ^ k * r)` of the truncation
`1_B g`. -/
theorem IsDoubling.setLAverage_ball_le_mul_setLAverage_indicator [OpensMeasurableSpace X]
    (hD : IsDoubling μ D) (g : X → ℝ≥0∞) (y : X) (r : ℝ) (k : ℕ) :
    ⨍⁻ z in ball y r, g z ∂μ ≤
      (D : ℝ≥0∞) ^ k * ⨍⁻ z in ball y (2 ^ k * r), (ball y r).indicator g z ∂μ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne (μ (ball y r)) ∞ with hmy | hmy
  · simp [setLAverage_eq, hmy]
  have hμ : μ (ball y (2 ^ k * r)) ≤ (D : ℝ≥0∞) ^ k * μ (ball y r) := by
    exact_mod_cast hD.measure_ball_two_pow_mul_le y r k
  have hind : ⨍⁻ z in ball y r, (ball y r).indicator g z ∂μ = ⨍⁻ z in ball y r, g z ∂μ := by
    rw [setLAverage_eq, setLAverage_eq, setLIntegral_indicator measurableSet_ball, inter_self]
  have hfin : μ (ball y (2 ^ k * r)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hmy) hμ
  have hsub : ball y r ⊆ ball y (2 ^ k * r) :=
    ball_subset_ball (le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num)))
  simpa only [ENNReal.rpow_one, hind] using
    rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (g := (ball y r).indicator g) zero_le_one
      hsub hfin hμ

end TauCeti
