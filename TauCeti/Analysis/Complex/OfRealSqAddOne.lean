/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The complex denominator `t² + 1` on the real axis

For real `t`, this denominator never vanishes and its norm is `1 + t²`.
-/

public section

namespace Complex

/-- The complex polynomial `z² + 1` has no real roots. -/
theorem ofReal_sq_add_one_ne_zero (t : ℝ) : (t : ℂ) ^ 2 + 1 ≠ 0 := by
  exact_mod_cast (by positivity : t ^ 2 + 1 ≠ 0)

/-- The norm of `z² + 1` on the real axis. -/
theorem norm_ofReal_sq_add_one (t : ℝ) : ‖(t : ℂ) ^ 2 + 1‖ = 1 + t ^ 2 := by
  rw [show (t : ℂ) ^ 2 + 1 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by positivity)]

end Complex
