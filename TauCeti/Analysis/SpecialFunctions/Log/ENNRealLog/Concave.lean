/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Analysis.Convex.ENNReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Concavity of the logarithm on `[0, ∞]`

The extended logarithm `ENNReal.log : ℝ≥0∞ → EReal`, with `log 0 = ⊥` and `log ∞ = ⊤`, is concave.
Its tangent inequality at `x + y`, evaluated at `x`, is `log x + y / (x + y) ≤ log (x + y)`. It
holds for all `x` and `y` in `[0, ∞]`, with the conventions `0 / 0 = ∞ / ∞ = 0`.

## Main results

* `ENNReal.concaveOn_log`: the extended logarithm is concave, with weights in `ℝ≥0`.
* `ENNReal.log_add_div_add_le_log_add`: the tangent inequality.
-/

public section

open Set
open scoped ENNReal NNReal

namespace ENNReal

/-- The extended logarithm is concave on `[0, ∞]`. -/
theorem concaveOn_log : ConcaveOn ℝ≥0 univ ENNReal.log :=
  (continuous_log.concaveOn_ennreal_ereal_iff fun _ ↦ log_ofReal_of_pos).2
    strictConcaveOn_log_Ioi.concaveOn

/-- The tangent inequality for the extended logarithm at `x + y`, evaluated at `x`. -/
theorem log_add_div_add_le_log_add (x y : ℝ≥0∞) :
    log x + ((y / (x + y) : ℝ≥0∞) : EReal) ≤ log (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne x ∞ with rfl | hx'
  · simp
  rcases eq_or_ne y ∞ with rfl | hy
  · simp
  have hx0 : 0 < x.toReal := toReal_pos hx hx'
  have hxy : 0 < x.toReal + y.toReal := by positivity
  have hdiv : y / (x + y) ≠ ∞ := div_ne_top hy (by simp [hx])
  rw [log_pos_real hx hx', log_pos_real (by simp [hx]) (add_ne_top.2 ⟨hx', hy⟩),
    ← EReal.coe_ennreal_toReal hdiv, ← EReal.coe_add, EReal.coe_le_coe_iff, toReal_div,
    toReal_add hx' hy]
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hxy hx0)
  rw [Real.log_div hxy.ne' hx0.ne', inv_div] at h
  have : y.toReal / (x.toReal + y.toReal) = 1 - x.toReal / (x.toReal + y.toReal) := by
    field_simp
    ring
  linarith

end ENNReal
