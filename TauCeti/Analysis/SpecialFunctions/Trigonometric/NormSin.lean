/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination

/-!
# The modulus of the complex sine

For a complex number `z = x + iy`, `|sin z|² = sin² x + sinh² y` (`Complex.norm_sq_sin_eq`). The
corresponding formula for `sinh` is `Complex.norm_sq_sinh_eq`.
-/

public section

namespace Complex

/-- `|sin z|² = sin² (Re z) + sinh² (Im z)`. -/
theorem norm_sq_sin_eq (z : ℂ) : ‖sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [sin_eq, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_mul,
    ← ofReal_mul, Complex.sq_norm, normSq_add_mul_I]
  linear_combination
    Real.sin z.re ^ 2 * Real.cosh_sq z.im + Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re

end Complex
