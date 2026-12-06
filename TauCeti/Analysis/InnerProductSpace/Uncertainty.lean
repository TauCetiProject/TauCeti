/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Robertson–Schrödinger uncertainty from the pair Gram determinant

For any two vectors `x`, `y` in a real or complex inner-product space, expanding `‖⟪x, y⟫_𝕜‖²`
into `(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)²` expresses the real part of `(Matrix.gram 𝕜 ![x, y]).det`
as `‖x‖² ‖y‖² - ((re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)²)`. Nonnegativity of that Gram determinant
gives the Robertson–Schrödinger inequality `(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)² ≤ ‖x‖² ‖y‖²`, and
saturation holds iff Cauchy–Schwarz is saturated.

Adapted from `naype888-cloud/nava-robertson-schrodinger` (`D1_CauchyGramInequality` and
`D2_Robertson`).
-/

public section

namespace InnerProductSpace

open scoped InnerProductSpace

universe u

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Robertson–Schrödinger uncertainty.** For any two vectors `x`, `y` in a real or complex
inner-product space, `(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)² ≤ ‖x‖² ‖y‖²`. -/
theorem sq_re_inner_add_sq_im_inner_le (x y : H) :
    RCLike.re ⟪x, y⟫_𝕜 ^ 2 + RCLike.im ⟪x, y⟫_𝕜 ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := (Matrix.posSemidef_gram 𝕜 ![x, y]).re_det_nonneg
  rw [Matrix.re_det_gram_fin_two_eq_norm_sq_sub] at h
  linarith

/-- Saturation of the Robertson–Schrödinger inequality:
`(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)² = ‖x‖² ‖y‖²` iff `‖⟪x, y⟫_𝕜‖ = ‖x‖ * ‖y‖`. -/
theorem sq_re_inner_add_sq_im_inner_eq_iff (x y : H) :
    RCLike.re ⟪x, y⟫_𝕜 ^ 2 + RCLike.im ⟪x, y⟫_𝕜 ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 ↔
      ‖⟪x, y⟫_𝕜‖ = ‖x‖ * ‖y‖ := by
  rw [← Matrix.re_det_gram_fin_two_eq_zero_iff (𝕜 := 𝕜),
    Matrix.re_det_gram_fin_two_eq_norm_sq_sub, sub_eq_zero, eq_comm]

end InnerProductSpace
