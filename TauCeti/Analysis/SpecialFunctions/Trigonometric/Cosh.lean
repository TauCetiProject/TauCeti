/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.EulerCosineProd

/-!
# Euler's product for the hyperbolic cosine

Euler's cosine product at a purely imaginary argument gives real quadratic factors for
the hyperbolic cosine.
-/

public section

open Filter Real

/-- Euler's product for the hyperbolic cosine, with real nonnegative factor increments. -/
theorem Real.hasProd_euler_cosh_prod (x : ℝ) :
    HasProd (fun j : ℕ ↦ 1 + (2 / ((2 * j + 1) * π) * x) ^ 2) (Real.cosh x) := by
  have h := Complex.hasProd_euler_cos_prod (x * Complex.I / π)
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    Complex.cos_mul_I] at h
  apply tendsto_ofReal_iff.mp
  rw [Complex.ofReal_cosh]
  refine h.congr fun s ↦ ?_
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  rw [div_pow, mul_pow, Complex.I_sq]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring
