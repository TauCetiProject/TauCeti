/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Derivatives of squared norms and curves of locally constant norm

Mathlib's `HasDerivWithinAt.norm_sq` differentiates `t ↦ ‖f t‖²` for a curve `f` in a real inner
product space. This file gives the same statement for a curve in an inner product space over
`𝕜 = ℝ` or `ℂ`, where the derivative is `2 Re ⟪f t, f'⟫`. For complex-valued curves of locally
constant norm, orthogonality has a pointwise form in terms of the conjugate of the curve value.

## Main statements

* `HasDerivWithinAt.norm_sq_re_inner`: if `f` has derivative `f'` within `s` at `x`, then
  `t ↦ ‖f t‖²` has derivative `2 Re ⟪f x, f'⟫` within `s` at `x`.
* `TauCeti.re_deriv_mul_conj_eq_zero_of_eventually_norm_eq`: the complex form of orthogonality
  from `IsLocalExtr.inner_fderiv_eq_zero` for locally constant norm.
* `TauCeti.norm_deriv_eq_abs_im_of_eventually_norm_eq_one`: at unit norm, the derivative
  norm equals the absolute imaginary part of its product with the conjugated curve value.
-/

public section

open RCLike
open scoped ComplexConjugate InnerProductSpace Topology

/-- A complex-valued function of locally constant norm is orthogonal to its derivative. -/
theorem TauCeti.re_deriv_mul_conj_eq_zero_of_eventually_norm_eq
    {v : ℝ → ℂ} {t c : ℝ} (hc : ∀ᶠ s in 𝓝 t, ‖v s‖ = c) :
    (deriv v t * conj (v t)).re = 0 := by
  have h := (isLocalExtr_const.congr (hc.mono fun _ hs ↦ hs.symm)).inner_fderiv_eq_zero 1
  rwa [fderiv_apply_one_eq_deriv, Complex.inner] at h

/-- For a complex-valued function of locally unit norm, the derivative norm equals the absolute
value of the imaginary part of the derivative times the conjugated function value. -/
theorem TauCeti.norm_deriv_eq_abs_im_of_eventually_norm_eq_one
    {v : ℝ → ℂ} {t : ℝ} (hunit : ∀ᶠ s in 𝓝 t, ‖v s‖ = 1) :
    ‖deriv v t‖ = |(deriv v t * conj (v t)).im| := by
  rw [Complex.abs_im_eq_norm.2 (TauCeti.re_deriv_mul_conj_eq_zero_of_eventually_norm_eq hunit),
    norm_mul, RCLike.norm_conj, hunit.self_of_nhds, mul_one]

variable (𝕜 : Type*) {F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- **The derivative of the squared norm.** If a curve `f` in an inner product space over `𝕜` has
derivative `f'` within `s` at `x`, then `t ↦ ‖f t‖²` has derivative `2 Re ⟪f x, f'⟫` within `s`
at `x`. -/
theorem HasDerivWithinAt.norm_sq_re_inner {f : ℝ → F} {f' : F} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (‖f ·‖ ^ 2) (2 * re ⟪f x, f'⟫_𝕜) s x := by
  convert (reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivWithinAt x (hf.inner 𝕜 hf) using 1
  · exact funext fun t ↦ (inner_self_eq_norm_sq (𝕜 := 𝕜) (f t)).symm
  · rw [reCLM_apply, map_add, ← inner_conj_symm f' (f x), conj_re]
    ring
