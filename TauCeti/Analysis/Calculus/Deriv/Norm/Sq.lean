/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The derivative of the squared norm of a curve in an `RCLike` inner product space

Mathlib's `HasDerivWithinAt.norm_sq` differentiates `t ↦ ‖f t‖²` for a curve `f` in a real inner
product space. This file gives the same statement for a curve in an inner product space over
`𝕜 = ℝ` or `ℂ`, where the derivative is `2 Re ⟪f t, f'⟫`.

## Main statements

* `HasDerivWithinAt.norm_sq_re_inner`: if `f` has derivative `f'` within `s` at `x`, then
  `t ↦ ‖f t‖²` has derivative `2 Re ⟪f x, f'⟫` within `s` at `x`.
* `DifferentiableAt.inner_deriv_deriv_deriv_eq_zero`: a curve with locally constant speed and
  differentiable velocity has orthogonal acceleration and velocity.
-/

public section

open RCLike
open scoped InnerProductSpace Topology

/-- In a real inner product space, differentiable velocity with locally constant norm is
orthogonal to its derivative. -/
theorem DifferentiableAt.inner_deriv_deriv_deriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ → E} {t c : ℝ}
    (hd : DifferentiableAt ℝ (deriv γ) t) (hc : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = c) :
    ⟪deriv (deriv γ) t, deriv γ t⟫_ℝ = 0 := by
  have hconst : HasDerivAt (fun s ↦ ‖deriv γ s‖ ^ 2) 0 t :=
    (hasDerivAt_const t (c ^ 2)).congr_of_eventuallyEq (hc.mono fun s hs ↦ by simp only [hs])
  rw [real_inner_comm]
  exact (mul_eq_zero.mp (hd.hasDerivAt.norm_sq.unique hconst)).resolve_left two_ne_zero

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
