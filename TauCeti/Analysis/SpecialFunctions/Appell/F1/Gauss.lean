/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.PrincipalBranch
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic

/-!
# Reduction of Appell's `F₁` to the Gauss function

When `β′ = 0` and `y` avoids the real ray `[1, ∞)`, Appell's `F₁` reduces to the Gauss
function of `x`. On `Complex.appellDomain1` this is an identity of principal branches.
For `x` on the ray, both functions are zero by convention.
The series identity `Complex.regularizedAppellF1Series_param_zero` gives the reduction
on the bidisc. The principal Gauss function gives the value even where the series diverges.

## Main results

* `Complex.regularizedAppellF1_param_zero_right` gives the reduction for the regularized
  functions for all complex parameters.
* `Complex.appellF1_param_zero_right` gives the classical formula. At a pole of `Γ(γ)`,
  both classical functions have value zero by convention.
-/

public section

namespace Complex

/-- If `1 - y ∈ slitPlane`, then `𝐅₁(α; β, 0; γ; x, y) = 𝐅(α, β; γ; x)` for every
complex `α, β, γ, x`. Both sides are zero on the cut `x ∈ [1, ∞)`. -/
@[simp]
theorem regularizedAppellF1_param_zero_right (a b c x : ℂ) {y : ℂ} (hy : 1 - y ∈ slitPlane) :
    regularizedAppellF1 a b 0 c x y = regularizedGaussHypergeometric a b c x := by
  by_cases hx : 1 - x ∈ slitPlane
  case neg => simp [hx]
  have h : (x, y) ∈ appellDomain1 := mem_appellDomain1.mpr ⟨hx, hy⟩
  refine IsAppellContinuation.regularizedAppellF1_eq
    (f := fun p ↦ regularizedGaussHypergeometric a b c p.1) ⟨?_, fun p hp ↦ ?_⟩ h
  · rw [appellDomain1_eq_prod]
    exact (analyticOnNhd_regularizedGaussHypergeometric a b c).fun_comp
      analyticOnNhd_fst Set.mapsTo_fst_prod
  · rw [regularizedAppellF1Series_param_zero]
    exact regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c
      (mem_appellBidisc.mp (appellSimplex_subset_appellBidisc hp)).1

/-- If `1 - y ∈ slitPlane`, then `F₁(α; β, 0; γ; x, y) = F(α, β; γ; x)` for every `x`.
Both sides are zero by convention on the cut `x ∈ [1, ∞)` or at a pole of `Γ(γ)`. -/
@[simp]
theorem appellF1_param_zero_right (a b c x : ℂ) {y : ℂ} (hy : 1 - y ∈ slitPlane) :
    appellF1 a b 0 c x y = gaussHypergeometric a b c x := by
  rw [appellF1_def, regularizedAppellF1_param_zero_right a b c x hy, gaussHypergeometric_def]

end Complex
