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

On either coordinate axis the reduction holds for all parameters, with both sides zero on
the cut. The identity theorem extends `Complex.regularizedAppellF1Series_zero` from the bidisc
to the axis `y = 0`, and symmetry gives the other axis.

## Main results

* `Complex.regularizedAppellF1_zero`, `Complex.regularizedAppellF1_zero_left`,
  `Complex.appellF1_zero` and `Complex.appellF1_zero_left` give the values on the axes.
* `Complex.regularizedAppellF1_param_zero_right` gives the reduction for the regularized
  functions for all complex parameters.
* `Complex.appellF1_param_zero_right` gives the classical formula. At a pole of `Γ(γ)`,
  both classical functions have value zero by convention.

## References

* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of
  *Encyclopedia of Special Functions: The Askey–Bateman Project*, Vol. II, 2020, §3.3.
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

/-- **The value on the axis `y = 0`**: `𝐅₁(α; β, β′; γ; x, 0) = 𝐅(α, β; γ; x)` for every `x`. Both
sides are `0` on the cut `x ∈ [1, ∞)`. -/
@[simp low]
theorem regularizedAppellF1_zero (a b b' c x : ℂ) :
    regularizedAppellF1 a b b' c x 0 = regularizedGaussHypergeometric a b c x := by
  by_cases hx : 1 - x ∈ slitPlane
  · have h0 : (1 : ℂ) - 0 ∈ slitPlane := by simp [one_mem_slitPlane]
    refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
      (f := fun w ↦ regularizedAppellF1 a b b' c w 0) (fun w hw ↦ ?_)
      (analyticOnNhd_regularizedGaussHypergeometric a b c) (fun w hw ↦ ?_) hx
    · exact ((isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd (w, 0)
        (mem_appellDomain1.2 ⟨hw, h0⟩)).curry_left
    · have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      dsimp only
      rw [regularizedAppellF1_eq_series _ _ _ _ (mem_appellBidisc.2 ⟨hw', by simp⟩),
        regularizedAppellF1Series_zero,
        regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw']
  · rw [regularizedAppellF1_of_notMem_appellDomain1 (by simp [hx]),
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hx]

/-- **The value on the axis `x = 0`**: `𝐅₁(α; β, β′; γ; 0, y) = 𝐅(α, β′; γ; y)` for every `y`. -/
@[simp low]
theorem regularizedAppellF1_zero_left (a b b' c y : ℂ) :
    regularizedAppellF1 a b b' c 0 y = regularizedGaussHypergeometric a b' c y := by
  rw [regularizedAppellF1_swap, regularizedAppellF1_zero]

/-- **The value on the axis `y = 0`** for the classical principal branch:
`F₁(α; β, β′; γ; x, 0) = F(α, β; γ; x)` for every `x`. -/
@[simp low]
theorem appellF1_zero (a b b' c x : ℂ) :
    appellF1 a b b' c x 0 = gaussHypergeometric a b c x := by
  rw [appellF1_def, regularizedAppellF1_zero, gaussHypergeometric_def]

/-- **The value on the axis `x = 0`** for the classical principal branch:
`F₁(α; β, β′; γ; 0, y) = F(α, β′; γ; y)` for every `y`. -/
@[simp low]
theorem appellF1_zero_left (a b b' c y : ℂ) :
    appellF1 a b b' c 0 y = gaussHypergeometric a b' c y := by
  rw [appellF1_def, regularizedAppellF1_zero_left, gaussHypergeometric_def]

end Complex
