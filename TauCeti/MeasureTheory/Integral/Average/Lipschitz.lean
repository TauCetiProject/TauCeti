/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Averages of Lipschitz functions

Let `f` be a `c`-Lipschitz real function on a pseudometric space and `s` a set of finite positive
measure inside the closed ball of radius `h` about a point `y`. Then the average of `f` over `s`
differs from `f y` by at most `c * h`. The point `y` need not lie in `s`, and no measurability of
`s` is needed. This is the estimate for one cell of a Riemann sum whose sample point is `y`.

## Main results

* `LipschitzWith.abs_sub_setAverage_le`: `|f y - ⨍ x in s, f x ∂μ| ≤ c * h`.
-/

public section

open MeasureTheory Metric Set
open scoped NNReal ENNReal

namespace LipschitzWith

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **The average of a Lipschitz function over a small set.** If `f` is `c`-Lipschitz and `s` is a
set of finite positive measure in the closed ball of radius `h` about `y`, then the average of `f`
over `s` differs from `f y` by at most `c * h`. -/
theorem abs_sub_setAverage_le {c : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith c f) {μ : Measure E}
    {s : Set E} (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞) {y : E} {h : ℝ} (hsh : s ⊆ closedBall y h) :
    |f y - ⨍ x in s, f x ∂μ| ≤ c * h := by
  have hbound (x : E) (hx : x ∈ closedBall y h) : ‖f y - f x‖ ≤ c * h := by
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul y x).trans (by gcongr; exact mem_closedBall'.1 hx)
  -- `f` is bounded on the measurable hull of `s` inside the ball, hence integrable on `s`.
  have hint : IntegrableOn f s μ := by
    set t := toMeasurable μ s ∩ closedBall y h
    have htμ : μ t ≠ ∞ := ((measure_mono inter_subset_left).trans_lt
      (by rwa [measure_toMeasurable, lt_top_iff_ne_top])).ne
    refine (Measure.integrableOn_of_bounded htμ hf.continuous.aestronglyMeasurable
      (M := |f y| + c * h) ?_).mono_set (subset_inter (subset_toMeasurable μ s) hsh)
    filter_upwards [ae_restrict_mem
      ((measurableSet_toMeasurable μ s).inter measurableSet_closedBall)] with x hx
    have := hbound x hx.2
    rw [Real.norm_eq_abs] at this ⊢
    linarith [abs_sub_abs_le_abs_sub (f x) (f y), abs_sub_comm (f y) (f x)]
  have hpos : 0 < μ.real s := ENNReal.toReal_pos hs0 hs
  have heq : f y - ⨍ x in s, f x ∂μ = (μ.real s)⁻¹ * ∫ x in s, (f y - f x) ∂μ := by
    rw [setAverage_eq, smul_eq_mul, integral_sub (integrableOn_const hs) hint, setIntegral_const,
      smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hpos.ne']
  rw [heq, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, ← Real.norm_eq_abs, mul_comm]
  exact norm_setIntegral_le_of_norm_le_const hs.lt_top fun x hx ↦ hbound x (hsh hx)

end LipschitzWith
