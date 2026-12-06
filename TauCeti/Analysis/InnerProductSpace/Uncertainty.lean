/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.Pair

/-!
# Robertson–Schrödinger uncertainty from the pair Gram determinant

For any two vectors `x`, `y` in a real or complex inner-product space, expanding `‖⟪x, y⟫_𝕜‖²`
into `(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)²` expresses the real part of `(Matrix.gram 𝕜 ![x, y]).det`
as `‖x‖² ‖y‖² - ((re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)²)`. Nonnegativity of that Gram determinant
gives the Robertson–Schrödinger inequality `(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)² ≤ ‖x‖² ‖y‖²`, and
saturation holds iff the real part of the Gram determinant vanishes.

Adapted from `naype888-cloud/nava-robertson-schrodinger` (`D1_CauchyGramInequality` and
`D2_Robertson`).
-/

public section

namespace InnerProductSpace

open scoped InnerProductSpace

universe u

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The real part of the `2 × 2` Gram determinant of `(x, y)` equals
`‖x‖² ‖y‖² - ((re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)²)`. -/
theorem re_det_gram_fin_two_eq_norm_sq_sub (x y : H) :
    RCLike.re (Matrix.gram 𝕜 ![x, y]).det =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - (RCLike.re ⟪x, y⟫_𝕜 ^ 2 + RCLike.im ⟪x, y⟫_𝕜 ^ 2) := by
  rw [Matrix.re_det_gram_fin_two, RCLike.norm_sq_eq_def]
  ring

/-- **Robertson–Schrödinger uncertainty.** For any two vectors `x`, `y` in a real or complex
inner-product space, `(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)² ≤ ‖x‖² ‖y‖²`. -/
theorem sq_re_inner_add_sq_im_inner_le (x y : H) :
    RCLike.re ⟪x, y⟫_𝕜 ^ 2 + RCLike.im ⟪x, y⟫_𝕜 ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := Matrix.re_det_gram_fin_two_nonneg (𝕜 := 𝕜) x y
  rw [re_det_gram_fin_two_eq_norm_sq_sub] at h
  linarith

/-- Saturation of the Robertson–Schrödinger inequality:
`(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)² = ‖x‖² ‖y‖²` iff the real part of the pair Gram determinant
vanishes. -/
theorem sq_re_inner_add_sq_im_inner_eq_iff (x y : H) :
    RCLike.re ⟪x, y⟫_𝕜 ^ 2 + RCLike.im ⟪x, y⟫_𝕜 ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 ↔
      RCLike.re (Matrix.gram 𝕜 ![x, y]).det = 0 := by
  rw [re_det_gram_fin_two_eq_norm_sq_sub, sub_eq_zero, eq_comm]

end InnerProductSpace
