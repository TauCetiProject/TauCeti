/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Norms of nonnegative real multiples in an `RCLike` normed space

For a nonnegative real `τ` and a vector `x` in a normed space over `K = ℝ` or `ℂ`:

* `RCLike.norm_ofReal_smul_of_nonneg`: `‖(τ : K) • x‖ = τ * ‖x‖`, the `RCLike` counterpart of
  `norm_smul_of_nonneg`;
* `RCLike.norm_sub_mul_le_norm_add_ofReal_smul`: the reverse triangle inequality
  `‖x‖ - τ * ‖y‖ ≤ ‖x + (τ : K) • y‖`.

For a scalar `z ∈ K` and any real `τ`, `RCLike.norm_one_add_ofReal_smul_le` is the second-order
bound `‖1 + τ z‖ ≤ 1 + τ re z + τ² ‖z‖² / 2`.
-/

public section

namespace RCLike

variable {K E : Type*} [RCLike K] [SeminormedAddCommGroup E] [NormedSpace K E] {τ : ℝ}

/-- The norm of a nonnegative real multiple, with the real scalar cast to `K`:
`‖(τ : K) • x‖ = τ * ‖x‖`. -/
theorem norm_ofReal_smul_of_nonneg (hτ : 0 ≤ τ) (x : E) : ‖(τ : K) • x‖ = τ * ‖x‖ := by
  rw [norm_smul, norm_ofReal, abs_of_nonneg hτ]

/-- Reverse triangle inequality for a nonnegative real multiple:
`‖x‖ - τ * ‖y‖ ≤ ‖x + (τ : K) • y‖`. -/
theorem norm_sub_mul_le_norm_add_ofReal_smul (hτ : 0 ≤ τ) (x y : E) :
    ‖x‖ - τ * ‖y‖ ≤ ‖x + (τ : K) • y‖ := by
  have h := norm_sub_norm_le x (-((τ : K) • y))
  rwa [norm_neg, norm_ofReal_smul_of_nonneg hτ, sub_neg_eq_add] at h

/-- A second-order upper bound for the norm near `1`:
`‖1 + τ z‖ ≤ 1 + τ re z + τ² ‖z‖² / 2` for every real `τ` and every scalar `z`. -/
theorem norm_one_add_ofReal_smul_le (τ : ℝ) (z : K) :
    ‖1 + (τ : K) • z‖ ≤ 1 + τ * re z + τ ^ 2 * ‖z‖ ^ 2 / 2 := by
  have h : ‖1 + (τ : K) • z‖ ^ 2 = 1 + 2 * τ * re z + τ ^ 2 * ‖z‖ ^ 2 := by
    simp only [smul_eq_mul, norm_sq_eq_def, map_add, one_re, one_im, re_ofReal_mul,
      im_ofReal_mul]
    ring
  nlinarith [sq_nonneg (‖1 + (τ : K) • z‖ - 1)]

end RCLike
