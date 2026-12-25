/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.Positivity

/-!
# Functions of two vectors proportional to the product of the squared norms

Let `F : V → V → ℝ≥0∞` be a function of two vectors such that `F v₀` and `F v` are both multiples of
`w ↦ ‖w‖²`. If `F v v₀ = F v₀ v` and `‖v₀‖ ≠ 0`, the multiple for `v` is determined by the one for
`v₀`, and `F v w` is a multiple of `‖v‖² ‖w‖²`, with a factor that does not depend on `v`.

## Main statements

* `TauCeti.eq_ofReal_mul_norm_sq_mul_norm_sq`: the formula for `F v w`.
-/

public section

open scoped ENNReal

namespace TauCeti

/-- **Comparison of constants through symmetry.** Let `F v₀ w = C₀ ‖w‖²` and `F v w = C ‖w‖²` for
all `w`, where `‖v₀‖ ≠ 0` and `F v v₀ = F v₀ v`. Then `F v w = (C₀ / ‖v₀‖²) ‖v‖² ‖w‖²` for all `w`.
Here real numbers are sent to `ℝ≥0∞` by `ENNReal.ofReal`. -/
theorem eq_ofReal_mul_norm_sq_mul_norm_sq {V : Type*} [Norm V] {F : V → V → ℝ≥0∞} {v₀ v : V}
    (hv₀ : ‖v₀‖ ≠ 0) (hF : F v v₀ = F v₀ v) {C₀ C : ℝ}
    (h₀ : ∀ w, F v₀ w = ENNReal.ofReal (C₀ * ‖w‖ ^ 2))
    (h : ∀ w, F v w = ENNReal.ofReal (C * ‖w‖ ^ 2)) (w : V) :
    F v w = ENNReal.ofReal (C₀ / ‖v₀‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2) := by
  have hpos : 0 < ‖v₀‖ ^ 2 := by positivity
  have hC : ENNReal.ofReal C = ENNReal.ofReal (C₀ / ‖v₀‖ ^ 2 * ‖v‖ ^ 2) := by
    rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos hpos, ← h₀, ← hF, h,
      ← ENNReal.ofReal_div_of_pos hpos, mul_div_cancel_right₀ _ hpos.ne']
  rw [h, ENNReal.ofReal_mul' (sq_nonneg _), hC, ← ENNReal.ofReal_mul' (sq_nonneg _)]

end TauCeti
