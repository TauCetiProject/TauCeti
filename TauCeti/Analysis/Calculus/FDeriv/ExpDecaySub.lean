/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Maps exponentially close to the same first-order jet

Let two maps `f` and `g` have, at a point `x`, values and derivatives within `C e^{-κ s}` and
`C' e^{-κ' s}` of the same value `a` and the same linear map `D`, for some `s ≥ 0`. Then the value
and the derivative of `f - g` at `x` are exponentially small at the slower rate `min κ κ'`. This is
how two solutions of an elliptic equation that converge exponentially to the same limit along an
end are shown to differ by a map that decays exponentially with its derivative.

## Main results

* `TauCeti.norm_sub_add_norm_fderiv_sub_le_exp`: the exponential bound on the value and the
  derivative of the difference.
-/

public section

namespace TauCeti

/-- **Maps exponentially close to the same first-order jet.** Let `f` and `g` be differentiable at
`x`, and suppose that their values and derivatives there are within `C e^{-κ s}` and `C' e^{-κ' s}`
of the same value `a` and the same linear map `D`, with `s ≥ 0`. Then the norms of the value and of
the derivative of `f - g` at `x` sum to at most `(max C 0 + max C' 0) e^{-min κ κ' s}`. -/
theorem norm_sub_add_norm_fderiv_sub_le_exp {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : E → F} {x : E} (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) {a : F}
    {D : E →L[𝕜] F} {C C' κ κ' s : ℝ} (hs : 0 ≤ s)
    (hfx : ‖f x - a‖ + ‖fderiv 𝕜 f x - D‖ ≤ C * Real.exp (-(κ * s)))
    (hgx : ‖g x - a‖ + ‖fderiv 𝕜 g x - D‖ ≤ C' * Real.exp (-(κ' * s))) :
    ‖(f - g) x‖ + ‖fderiv 𝕜 (f - g) x‖ ≤
      (max C 0 + max C' 0) * Real.exp (-(min κ κ' * s)) := by
  -- Both bounds are at most the bound at the slower rate.
  have hexp {A δ : ℝ} (hδ : min κ κ' ≤ δ) :
      A * Real.exp (-(δ * s)) ≤ max A 0 * Real.exp (-(min κ κ' * s)) := by
    gcongr
    exact le_max_left _ _
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (f x) a (g x)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (fderiv 𝕜 f x) D (fderiv 𝕜 g x)
  rw [norm_sub_rev a] at h₁
  rw [norm_sub_rev D] at h₂
  rw [fderiv_sub hf hg, Pi.sub_apply, add_mul]
  linarith [hfx.trans (hexp (min_le_left κ κ')), hgx.trans (hexp (min_le_right κ κ'))]

end TauCeti
