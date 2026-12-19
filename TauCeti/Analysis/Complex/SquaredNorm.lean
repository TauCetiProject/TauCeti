/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

/-!
# Squared norm of a complex number plus a scaled conjugate

`Complex.sq_norm_add_mul_conj` expands the squared norm as a quadratic polynomial in the
real and imaginary parts of the complex number.
-/

public section

open Complex
open scoped ComplexConjugate

/-- Expand the squared norm of `z + μ * conj z` in real coordinates. -/
theorem Complex.sq_norm_add_mul_conj (μ z : ℂ) :
    ‖z + μ * conj z‖ ^ 2 =
      (1 + ‖μ‖ ^ 2 + 2 * μ.re) * z.re ^ 2 + 4 * μ.im * z.re * z.im +
        (1 + ‖μ‖ ^ 2 - 2 * μ.re) * z.im ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring
