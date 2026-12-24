/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Maps with uniformly positive derivative

Let `f : E → E` be a differentiable map of a real inner product space whose derivative satisfies
`c ‖v‖² ≤ ⟪Df(x) v, v⟫` for all `x` and `v`. Integrating along the segment from `y` to `x` gives
the strong monotonicity

`c ‖x - y‖² ≤ ⟪f x - f y, x - y⟫`

(`TauCeti.mul_norm_sub_sq_le_inner_sub_of_le_inner_fderiv`), so `f` expands distances by at least
the factor `c` (`TauCeti.mul_norm_sub_le_norm_sub_of_le_inner_fderiv`).

A radial map `x ↦ β (‖x‖²) • x` with `β` nondecreasing and `κ ≤ β` satisfies the bound on its
derivative with the constant `κ` (`TauCeti.le_inner_fderiv_comp_norm_sq_smul`).
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → E} {c : ℝ}

/-- **Strong monotonicity from the derivative.** If `c ‖v‖² ≤ ⟪Df(x) v, v⟫` for all `x` and `v`,
then `c ‖x - y‖² ≤ ⟪f x - f y, x - y⟫` for all `x` and `y`. -/
theorem mul_norm_sub_sq_le_inner_sub_of_le_inner_fderiv (hf : Differentiable ℝ f)
    (hc : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ f x v, v⟫) (x y : E) :
    c * ‖x - y‖ ^ 2 ≤ ⟪f x - f y, x - y⟫ := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ ⟪f (y + s • (x - y)), x - y⟫)
      ⟪fderiv ℝ f (y + s • (x - y)) (x - y), x - y⟫ s := by
    have hl : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) s := by
      simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
    simpa using ((hf _).hasFDerivAt.comp_hasDerivAt s hl).inner ℝ (hasDerivAt_const s (x - y))
  have h := mul_sub_le_image_sub_of_le_deriv (fun s ↦ (hd s).differentiableAt)
    (C := c * ‖x - y‖ ^ 2) (fun s ↦ by rw [(hd s).deriv]; exact hc _ _) zero_le_one
  simpa [inner_sub_left] using h

/-- If `c ‖v‖² ≤ ⟪Df(x) v, v⟫` for all `x` and `v`, then `f` expands distances by at least the
factor `c`. -/
theorem mul_norm_sub_le_norm_sub_of_le_inner_fderiv (hf : Differentiable ℝ f)
    (hc : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ f x v, v⟫) (x y : E) :
    c * ‖x - y‖ ≤ ‖f x - f y‖ :=
  mul_norm_le_norm_of_mul_norm_sq_le_re_inner (𝕜 := ℝ)
    (by simpa using mul_norm_sub_sq_le_inner_sub_of_le_inner_fderiv hf hc x y)

/-- A radial map `x ↦ β (‖x‖²) • x` with `β` nondecreasing and `κ ≤ β` has derivative at least
`κ`: `κ ‖v‖² ≤ ⟪Df(x) v, v⟫` for all `x` and `v`. -/
theorem le_inner_fderiv_comp_norm_sq_smul {β : ℝ → ℝ} {κ : ℝ} (hβ : Differentiable ℝ β)
    (hmono : Monotone β) (hκ : ∀ s, κ ≤ β s) (x v : E) :
    κ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun x : E ↦ β (‖x‖ ^ 2) • x) x v, v⟫ := by
  have hd : HasFDerivAt (fun x : E ↦ β (‖x‖ ^ 2) • x) _ x :=
    ((hβ _).hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).fun_smul
      (hasFDerivAt_id x)
  have hinner : ⟪fderiv ℝ (fun x : E ↦ β (‖x‖ ^ 2) • x) x v, v⟫ =
      β (‖x‖ ^ 2) * ‖v‖ ^ 2 + 2 * (deriv β (‖x‖ ^ 2) * ⟪x, v⟫ ^ 2) := by
    rw [hd.fderiv]
    simp [inner_add_left, inner_smul_left]
    ring
  rw [hinner]
  nlinarith [mul_le_mul_of_nonneg_right (hκ (‖x‖ ^ 2)) (sq_nonneg ‖v‖),
    mul_nonneg (hmono.deriv_nonneg (x := ‖x‖ ^ 2)) (sq_nonneg ⟪x, v⟫)]

end TauCeti
