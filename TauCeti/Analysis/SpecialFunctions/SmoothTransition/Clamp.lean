/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Clamping the position of a smooth transition

The translate `x ↦ Real.smoothTransition (x - l)` of the smooth transition runs from `0` to `1` on
`[l, l + 1]`. At a point `x ∈ [1, T]` it has the value `1` for every position `l ≤ 0` and the value
`0` for every position `l ≥ T`, so its value only depends on `l` clamped to `[0, T]`.

## Main results

* `Real.smoothTransition.sub_max_min`: for `1 ≤ x ≤ T`, clamping the position `l` to `[0, T]` does
  not change `Real.smoothTransition (x - l)`.
-/

public section

namespace Real.smoothTransition

/-- **Clamping the position of a smooth transition.** At a point `x ∈ [1, T]` the smooth transition
starting at `l` does not change when `l` is clamped to `[0, T]`: a transition starting below `0` is
complete at `x`, and one starting beyond `T` has not begun. -/
theorem sub_max_min {x T : ℝ} (hx : 1 ≤ x) (hT : x ≤ T) (l : ℝ) :
    smoothTransition (x - max 0 (min l T)) = smoothTransition (x - l) := by
  rcases le_total l 0 with hl | hl
  · rw [max_eq_left ((min_le_left l T).trans hl), one_of_one_le (by linarith),
      one_of_one_le (by linarith)]
  rcases le_total l T with hlT | hlT
  · rw [min_eq_left hlT, max_eq_right hl]
  · rw [min_eq_right hlT, max_eq_right (by linarith), zero_of_nonpos (by linarith),
      zero_of_nonpos (by linarith)]

end Real.smoothTransition
