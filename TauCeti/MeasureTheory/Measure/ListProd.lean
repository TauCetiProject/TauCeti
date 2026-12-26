/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Products of measures of sets along a list

For independent trials, the probability that the trials along a list all succeed is the product of
the measures of the corresponding sets. This file relates such a product, taken in `ℝ≥0∞`, to the
real-valued measures of the sets.

## Main results

* `MeasureTheory.list_prod_measure_ne_zero_of_measureReal_pos`: the product along a list of the
  measures of sets of positive real measure is not zero.
-/

public section

namespace MeasureTheory

/-- If every set `s b`, for `b` in the list `l`, has positive real measure, then the product of the
measures `μ (s b)` along `l` is not zero. -/
theorem list_prod_measure_ne_zero_of_measureReal_pos {α β : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {l : List β} {s : β → Set α} (h : ∀ b ∈ l, 0 < μ.real (s b)) :
    (l.map fun b ↦ μ (s b)).prod ≠ 0 := by
  refine List.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨b, hb, h0⟩ := List.mem_map.1 h0
  exact (h b hb).ne' (by simp [measureReal_def, h0])

end MeasureTheory
