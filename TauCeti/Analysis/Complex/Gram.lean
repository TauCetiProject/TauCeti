/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Real Gram coordinates on the complex plane

The diagonal of a symmetric real bilinear form on `ℂ` is a quadratic polynomial in
the real and imaginary parts. The same expansion gives the squared norm of the
image of `z` under the real-linear map `z ↦ z + μ * conj z`.

## Main declarations

* `LinearMap.BilinForm.IsSymm.apply_self_eq_re_im` expands the diagonal in the basis `1, I`.
* `Complex.sq_norm_add_mul_conj` gives the coefficients for the squared norm.
-/

public section

open scoped ComplexConjugate

namespace LinearMap.BilinForm

open Complex

/-- The diagonal of a symmetric real bilinear form on `ℂ`, in the basis `1, I`. -/
theorem IsSymm.apply_self_eq_re_im {B : LinearMap.BilinForm ℝ ℂ}
    (hs : B.IsSymm) (z : ℂ) :
    B z z = B 1 1 * z.re ^ 2 + 2 * B 1 I * z.re * z.im + B I I * z.im ^ 2 := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs.eq I 1]
  ring

end LinearMap.BilinForm

namespace Complex

/-- Expand the squared norm of `z + μ * conj z` in real coordinates. -/
theorem sq_norm_add_mul_conj (μ z : ℂ) :
    ‖z + μ * conj z‖ ^ 2 =
      (1 + ‖μ‖ ^ 2 + 2 * μ.re) * z.re ^ 2 + 4 * μ.im * z.re * z.im +
        (1 + ‖μ‖ ^ 2 - 2 * μ.re) * z.im ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

end Complex
