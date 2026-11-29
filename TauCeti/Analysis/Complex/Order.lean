/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Linarith

/-!
# Order lemmas for complex numbers

For any nonzero `z : ℂ` satisfying `z ≤ 1` in `ComplexOrder`, its reciprocal `z⁻¹` lies outside
the real image of `[0, 1)` (`Complex.inv_notMem_image_ofReal_Ico_of_le_one`).
-/

public section

namespace Complex

open scoped ComplexOrder

/-- If `z ≠ 0` and `z ≤ 1` in the complex partial order, then `z⁻¹` lies outside the real image
of `[0, 1)`. -/
theorem inv_notMem_image_ofReal_Ico_of_le_one {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≤ 1) :
    z⁻¹ ∉ ((↑) : ℝ → ℂ) '' Set.Ico 0 1 := by
  rintro ⟨t, ⟨ht0, ht1⟩, hteq⟩
  have hre : z.re ≤ 1 := (Complex.le_def.mp hz1).1
  have hmul := congrArg Complex.re (inv_mul_cancel₀ hz0)
  rw [← hteq, re_ofReal_mul, one_re] at hmul
  nlinarith

end Complex
