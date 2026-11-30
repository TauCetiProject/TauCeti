/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Complex exponentials with a real parameter

The derivative of `t ↦ exp(c * t)` for a complex constant `c` is taken with respect to
real time. This is the derivative used for complex integrating factors in real-time ODEs.
The same file bounds oscillatory exponentials with nonnegative frequency and parameter on the
closed upper half-plane, where multiplication by the exponential is norm-contracting.
-/

public section

namespace Complex

/-- Differentiation of a complex exponential along a real parameter line. -/
theorem hasDerivAt_exp_mul_ofReal (c : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ exp (c * r)) (c * exp (c * s)) s := by
  have h := ((hasDerivAt_id (s : ℂ)).const_mul c).cexp.comp_ofReal
  simpa [mul_comm] using h

open scoped ComplexOrder

/-- For `0 ≤ c` in the complex order and nonnegative `u` and imaginary part of `z`,
`exp (c * I * (u * z))` has norm at most one. -/
theorem norm_exp_mul_I_mul_ofReal_mul_le_one {c z : ℂ} {u : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hz : 0 ≤ z.im) :
    ‖exp (c * I * (u * z))‖ ≤ 1 := by
  obtain ⟨hre, him⟩ := nonneg_iff.1 hc
  have hc' : c = (c.re : ℂ) := Complex.ext rfl him.symm
  rw [mul_right_comm, hc', norm_exp_mul_I, im_ofReal_mul, im_ofReal_mul, Real.exp_le_one_iff,
    neg_nonpos]
  exact mul_nonneg hre (mul_nonneg hu hz)

/-- Multiplication by the same upper-half-plane exponential does not increase the norm. -/
theorem norm_mul_exp_mul_I_mul_ofReal_mul_le_norm (a : ℂ) {c z : ℂ} {u : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hz : 0 ≤ z.im) :
    ‖a * exp (c * I * (u * z))‖ ≤ ‖a‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_mul_I_mul_ofReal_mul_le_one hc hu hz)

end Complex
