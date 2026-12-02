/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The radial profile `r e^{φ(r²)}`

For `φ : ℝ → ℝ`, the function `b(r) = r e^{φ(r²)}` is the radial profile of the rotationally
symmetric conformal factor `e^{2φ(|x|²)}`: for the flat metric rescaled by this factor, the sphere
`{|x| = r}` is a round sphere of radius `b(r)`. Its derivative is
`b′(r) = e^{φ(r²)} (1 + 2r² φ′(r²))` (`TauCeti.deriv_mul_exp_comp_sq`).
-/

public section

namespace TauCeti

/-- For `b(r) = r e^{φ(r²)}`, `b′(r) = e^{φ(r²)} (1 + 2r² φ′(r²))`. -/
theorem deriv_mul_exp_comp_sq {φ : ℝ → ℝ} {r : ℝ} (hφ : DifferentiableAt ℝ φ (r ^ 2)) :
    deriv (fun s : ℝ ↦ s * Real.exp (φ (s ^ 2))) r =
      Real.exp (φ (r ^ 2)) * (1 + 2 * r ^ 2 * deriv φ (r ^ 2)) := by
  have h : HasDerivAt (fun s : ℝ ↦ s * Real.exp (φ (s ^ 2))) _ r :=
    (hasDerivAt_id' r).mul (HasDerivAt.comp (h := fun s : ℝ ↦ s ^ 2) r hφ.hasDerivAt
      (hasDerivAt_pow 2 r)).exp
  rw [h.deriv]
  simp only [Function.comp_apply]
  push_cast
  ring

end TauCeti
