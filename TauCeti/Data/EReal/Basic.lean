/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic

/-!
# Order and the real part of extended reals

`EReal.abs_le_abs_toReal_add_abs` bounds a real number squeezed between an extended real `a ≠ ⊥`
and a real `M`: it satisfies `|b| ≤ |a.toReal| + |M|`. This is the domination used to pass
integrals of approximations from above of a function with values in `[-∞, ∞)` to the limit.
-/

public section

namespace EReal

/-- A real `b` between an extended real `a ≠ ⊥` and a real `M` satisfies
`|b| ≤ |a.toReal| + |M|`. -/
theorem abs_le_abs_toReal_add_abs {a : EReal} {b M : ℝ} (ha : a ≠ ⊥) (hab : a ≤ b)
    (hbM : b ≤ M) : |b| ≤ |a.toReal| + |M| := by
  rw [← coe_toReal (ne_top_of_le_ne_top (coe_ne_top b) hab) ha, EReal.coe_le_coe_iff] at hab
  exact (abs_le_max_abs_abs hab hbM).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

end EReal
