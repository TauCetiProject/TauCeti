/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Average

/-!
# Averages of Lipschitz functions

Let `f` be a `c`-Lipschitz function from a pseudometric space to a real Banach space and `s` a set
of finite positive measure inside the closed ball of radius `h` about a point `y`. Then the average
of `f` over `s` differs from `f y` by at most `c * h` in norm. The point `y` need not lie in `s`,
and no measurability of `s` is needed. This is the estimate for one cell of a Riemann sum whose
sample point is `y`.

## Main results

* `LipschitzWith.norm_sub_setAverage_le`: `‖f y - ⨍ x in s, f x ∂μ‖ ≤ c * h`.
* `LipschitzWith.abs_sub_setAverage_le`: the same bound with `|·|` for a real function.
-/

public section

open MeasureTheory Metric Set
open scoped NNReal ENNReal

namespace LipschitzWith

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The average of a Lipschitz function over a small set.** If `f` is `c`-Lipschitz and `s` is a
set of finite positive measure in the closed ball of radius `h` about `y`, then the average of `f`
over `s` differs from `f y` by at most `c * h` in norm. -/
theorem norm_sub_setAverage_le [SecondCountableTopologyEither E F] {c : ℝ≥0} {f : E → F}
    (hf : LipschitzWith c f) {μ : Measure E} {s : Set E} (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞) {y : E}
    {h : ℝ} (hsh : s ⊆ closedBall y h) :
    ‖f y - ⨍ x in s, f x ∂μ‖ ≤ c * h := by
  have hbound (x : E) (hx : x ∈ closedBall y h) : ‖f y - f x‖ ≤ c * h := by
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul y x).trans (by gcongr; exact mem_closedBall'.1 hx)
  -- `f` is bounded on the measurable hull of `s` inside the ball, hence integrable on `s`.
  have hint : IntegrableOn f s μ := by
    set t := toMeasurable μ s ∩ closedBall y h
    have htμ : μ t ≠ ∞ := ((measure_mono inter_subset_left).trans_lt
      (by rwa [measure_toMeasurable, lt_top_iff_ne_top])).ne
    refine (Measure.integrableOn_of_bounded htμ hf.continuous.aestronglyMeasurable
      (M := ‖f y‖ + c * h) ?_).mono_set (subset_inter (subset_toMeasurable μ s) hsh)
    filter_upwards [ae_restrict_mem
      ((measurableSet_toMeasurable μ s).inter measurableSet_closedBall)] with x hx
    have := hbound x hx.2
    linarith [norm_sub_norm_le (f x) (f y), norm_sub_rev (f y) (f x)]
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hs0
  rw [← setAverage_const hs0 hs (f y), ← setAverage_sub (integrableOn_const hs) hint]
  exact TauCeti.norm_setAverage_le_of_norm_le_const ((norm_nonneg _).trans (hbound x₀ (hsh hx₀)))
    fun x hx ↦ hbound x (hsh hx)

/-- **The average of a real Lipschitz function over a small set.** If `f` is `c`-Lipschitz and `s`
is a set of finite positive measure in the closed ball of radius `h` about `y`, then the average of
`f` over `s` differs from `f y` by at most `c * h`. -/
theorem abs_sub_setAverage_le {c : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith c f) {μ : Measure E}
    {s : Set E} (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞) {y : E} {h : ℝ} (hsh : s ⊆ closedBall y h) :
    |f y - ⨍ x in s, f x ∂μ| ≤ c * h :=
  hf.norm_sub_setAverage_le hs0 hs hsh

end LipschitzWith
