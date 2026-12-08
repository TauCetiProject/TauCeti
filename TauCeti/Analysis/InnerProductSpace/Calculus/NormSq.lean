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
# The derivative of the squared norm along a curve

Mathlib's `HasDerivWithinAt.norm_sq` differentiates `t ↦ ‖f t‖²` for a curve `f` in a real inner
product space. This file gives the same derivative `2 Re ⟪f t, f'⟫` for a curve in an inner product
space over `ℝ` or `ℂ`, as needed for energy estimates in complex Hilbert spaces.

## Main results

* `HasDerivWithinAt.norm_sq_re_inner`: `t ↦ ‖f t‖²` has derivative `2 Re ⟪f t, f'⟫` within `s`.
-/

public section

open scoped InnerProductSpace

variable (𝕜 : Type*) {F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- The derivative of `‖f‖²` along a curve `f` in an inner product space over `𝕜` is
`2 Re ⟪f, f'⟫`. -/
theorem HasDerivWithinAt.norm_sq_re_inner {f : ℝ → F} {f' : F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * RCLike.re ⟪f t, f'⟫_𝕜) s t := by
  have := RCLike.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hf.inner 𝕜 hf)
  convert this using 1
  · exact funext fun σ ↦ (inner_self_eq_norm_sq (𝕜 := 𝕜) (f σ)).symm
  · rw [RCLike.reCLM_apply, map_add, ← inner_conj_symm f', RCLike.conj_re]
    ring
