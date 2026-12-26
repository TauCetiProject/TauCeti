/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The derivative of a negative power of the norm

At a nonzero point `x` of a real normed space at which the norm is differentiable, the function
`y ↦ s / ‖y‖ ^ m` has derivative `-(s * m) / ‖x‖ ^ (m + 1)` times the derivative of the norm
(`TauCeti.hasFDerivAt_div_norm_pow`). In an inner product space the norm is differentiable at every
nonzero point.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `y ↦ s / ‖y‖ ^ m` at a nonzero point at which the norm is differentiable. -/
theorem hasFDerivAt_div_norm_pow (s : ℝ) (m : ℕ) {x : E} (hx : x ≠ 0)
    (hd : DifferentiableAt ℝ (‖·‖ : E → ℝ) x) :
    HasFDerivAt (fun y : E ↦ s / ‖y‖ ^ m)
      ((-(s * m) / ‖x‖ ^ (m + 1)) • fderiv ℝ (‖·‖ : E → ℝ) x) x := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h : HasDerivAt (fun t : ℝ ↦ s / t ^ m) (-(s * m) / ‖x‖ ^ (m + 1)) ‖x‖ := by
    refine ((hasDerivAt_const ‖x‖ s).fun_div (hasDerivAt_pow m ‖x‖) (pow_ne_zero m hx')).congr_deriv
      ?_
    rcases m with - | m
    · simp
    · rw [Nat.add_sub_cancel]
      field_simp
      ring
  exact h.comp_hasFDerivAt x hd.hasFDerivAt

end TauCeti
