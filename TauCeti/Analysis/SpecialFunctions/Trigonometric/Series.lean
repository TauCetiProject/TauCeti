/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Power series for sine and cosine of a product

Separate the powers of the scaling parameter from the coefficients for termwise integration.
-/

public section

open scoped Nat

namespace Complex

/-- The power series of `sin (s z)` in `s`. -/
theorem hasSum_sin_mul (s z : ℂ) :
    HasSum (fun k : ℕ ↦ s ^ (2 * k + 1) * ((-1) ^ k * z ^ (2 * k + 1) / (2 * k + 1)!))
      (Complex.sin (s * z)) :=
  (Complex.hasSum_sin (s * z)).congr_fun fun k ↦ by rw [mul_pow]; ring

/-- The power series of `cos (s z)` in `s`. -/
theorem hasSum_cos_mul (s z : ℂ) :
    HasSum (fun k : ℕ ↦ s ^ (2 * k) * ((-1) ^ k * z ^ (2 * k) / (2 * k)!))
      (Complex.cos (s * z)) :=
  (Complex.hasSum_cos (s * z)).congr_fun fun k ↦ by rw [mul_pow]; ring

end Complex
