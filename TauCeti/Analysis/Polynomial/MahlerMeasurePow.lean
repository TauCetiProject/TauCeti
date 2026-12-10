/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# The Mahler measure of powers and of `X`

The Mahler measure of a complex polynomial is multiplicative, so it commutes with powers. The
Mahler measure of `X` is `1`, so the Mahler measure of `X ^ n` is `1` too.

## Main statements

* `Polynomial.mahlerMeasure_pow`: `M(p ^ n) = M(p) ^ n`.
* `Polynomial.mahlerMeasure_X`: `M(X) = 1`.
-/

public section

namespace Polynomial

/-- The Mahler measure of a power is the power of the Mahler measure. -/
@[simp]
theorem mahlerMeasure_pow (p : ℂ[X]) (n : ℕ) : (p ^ n).mahlerMeasure = p.mahlerMeasure ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mahlerMeasure_one]
  | succ n ih => rw [pow_succ, pow_succ, mahlerMeasure_mul, ih]

/-- The Mahler measure of `X` is `1`. -/
@[simp]
theorem mahlerMeasure_X : (X : ℂ[X]).mahlerMeasure = 1 := by
  simpa using mahlerMeasure_X_sub_C 0

end Polynomial
