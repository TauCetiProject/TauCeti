/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.Basic

/-!
# Derivatives that vanish at points accumulating at a point

If the derivative of a function `g` between normed spaces vanishes at the points `w₀ + t • a` in
the directions `u + t • c` for `t` in a set accumulating at `0`, and the derivative of `g` is
differentiable at `w₀` with derivative `D₂`, then the derivative of `g` at `w₀` sends `c` to
`-D₂ a u`: the function `t ↦ g' (w₀ + t • a) (u + t • c)` has zeros accumulating at `0`, so its
derivative there vanishes. The points `t = k⁻¹`, `k : ℕ`, are the typical case.

For `g` on a product `F₁ × F₂` of complex normed spaces, applied to directions `(v, t • T' l)` for
an `ℝ`-linear `T'` and `l` in a set that spans `F₂` over `ℝ`, this shows that the derivative of `g`
in the second factor vanishes on `T' (I • y) - I • T' y`. This is one ingredient in proving that
the parameter map of a family of complex tori over a ball is an immersion, under the condition that
the derivative of the periods is not `ℂ`-linear in any nonzero direction of the base: torsion
sections that stay constant along a direction `v` of the base make the derivative of the periods
along `v` `ℂ`-linear.

## Main results

* `HasFDerivAt.fderiv_apply_eq_neg_of_frequently_eq_zero`
* `TauCeti.fderiv_sub_I_smul_eq_zero_of_frequently_eq_zero`

## Provenance

Adapted from `fderiv_apply_eq_neg_of_eventually_eq_zero` and
`fderiv_sub_I_smul_eq_zero_of_eventually_eq_zero` in
`src/Lib/Shimura/IntegralModel/BallImmersion.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where they are used in
`New.Variety.AnalyticFamily.isHolomorphicImmersionAt_of_holomorphicAt` for zeros at `t = k⁻¹`.
-/

public section

open Filter Topology

/-- Let `g` be a function between normed spaces over `𝕜` whose derivative has the derivative `D₂`
at `w₀`. Suppose that, for `t` in a set accumulating at `0`, the derivative of `g` at `w₀ + t • a`
vanishes in the direction `u + t • c`. Then the derivative of `g` at `w₀` sends `c` to `-D₂ a u`. -/
theorem HasFDerivAt.fderiv_apply_eq_neg_of_frequently_eq_zero {𝕜 F G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {g : F → G} {D₂ : F →L[𝕜] F →L[𝕜] G} {w₀ a u c : F}
    (hD₂ : HasFDerivAt (fderiv 𝕜 g) D₂ w₀)
    (h_zero : ∃ᶠ t in 𝓝[≠] (0 : 𝕜), fderiv 𝕜 g (w₀ + t • a) (u + t • c) = 0) :
    fderiv 𝕜 g w₀ c = -D₂ a u := by
  -- `δ t` is the derivative of `g` at `w₀ + t • a` in the direction `u + t • c`; its zeros
  -- accumulate at `0`, so its derivative at `0` is zero.
  let δ (t : 𝕜) : G := fderiv 𝕜 g (w₀ + t • a) (u + t • c)
  have hδ : HasDerivAt δ (D₂ a u + fderiv 𝕜 g w₀ c) 0 :=
    ((hD₂.hasLineDerivAt a).clm_apply ((hasFDerivAt_id u).hasLineDerivAt c)).congr_deriv (by simp)
  rw [← add_eq_zero_iff_eq_neg', ← hδ.deriv]
  exact deriv_zero_of_frequently_const h_zero

namespace TauCeti

open Submodule

/-- Let `g : F₁ × F₂ → G` be a function on a product of complex normed spaces whose derivative is
differentiable at `(b, 0)`, let `L ⊆ F₂` span `F₂` over `ℝ`, and let `T' : F₂ →ₗ[ℝ] F₂` be an
`ℝ`-linear map. Suppose that for some `v : F₁` and every `l ∈ L`, the derivative of `g` at
`(b, t • l)` in the direction `(v, t • T' l)` vanishes for `t` in a set accumulating at `0`. Then
for every `y : F₂`, the derivative of `g` at `(b, 0)` vanishes on
`(0, T' (Complex.I • y) - Complex.I • T' y)`. -/
theorem fderiv_sub_I_smul_eq_zero_of_frequently_eq_zero {F₁ F₂ G : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {g : F₁ × F₂ → G} {b : F₁} (v : F₁)
    (hD : DifferentiableAt ℂ (fderiv ℂ g) (b, 0)) {L : Set F₂} (hL : span ℝ L = ⊤)
    (T' : F₂ →ₗ[ℝ] F₂)
    (h_zero : ∀ l ∈ L, ∃ᶠ t in 𝓝[≠] (0 : ℂ), fderiv ℂ g (b, t • l) (v, t • T' l) = 0)
    (y : F₂) :
    fderiv ℂ g (b, 0) (0, T' (Complex.I • y) - Complex.I • T' y) = 0 := by
  -- `D₂` is the second derivative of `g` at `(b, 0)`.
  obtain ⟨D₂, hD₂⟩ := hD
  set i : F₂ →L[ℂ] F₁ × F₂ := .inr ℂ F₁ F₂
  have hi (z : F₂) : i z = (0, z) := ContinuousLinearMap.inr_apply z
  -- The derivative of `g` along `(0, T' y)` is given by the second derivative `D₂`, linearly in
  -- `y`: both sides are `ℝ`-linear in `y` and agree on the spanning set `L`.
  have h_fderiv_T'_eq (y : F₂) :
      fderiv ℂ g (b, 0) (i (T' y)) = -D₂ (i y) (v, 0) := by
    refine LinearMap.congr_fun (LinearMap.ext_on
      (f := (((fderiv ℂ g (b, 0)).comp i).toLinearMap.restrictScalars ℝ).comp T')
      (g := -((D₂.flip (v, 0)).comp i).toLinearMap.restrictScalars ℝ) hL fun l hl ↦ ?_) y
    refine hD₂.fderiv_apply_eq_neg_of_frequently_eq_zero ((h_zero l hl).mono fun t ht ↦ ?_)
    simpa [hi] using ht
  -- The right side of `h_fderiv_T'_eq` is `ℂ`-linear in `y`.
  rw [← hi]
  simp [h_fderiv_T'_eq]

end TauCeti
