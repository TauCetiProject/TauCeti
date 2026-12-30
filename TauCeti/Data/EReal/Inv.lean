/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
import Mathlib.Basic.ENNReal.Inv

/-!
# Inverses in `[0, ∞]`, read in the extended real numbers

The inverse of a positive real number is the same in `ℝ` and in `[0, ∞]`. This file states this
equality in `EReal`, where the two inverses can be compared.
-/

public section

open scoped ENNReal

namespace EReal

/-- The inverse of a positive real number, computed in `[0, ∞]`, is its real inverse. This fails for
`x ≤ 0`, where the inverse computed in `[0, ∞]` is `∞`. -/
theorem coe_ennreal_inv_ofReal {x : ℝ} (hx : 0 < x) :
    (((ENNReal.ofReal x)⁻¹ : ℝ≥0∞) : EReal) = ((x⁻¹ : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_inv_of_pos hx, coe_ennreal_ofReal, max_eq_left (inv_pos.2 hx).le]

end EReal
