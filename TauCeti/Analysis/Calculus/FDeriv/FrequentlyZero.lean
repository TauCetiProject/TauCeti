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
# Families of linear maps that vanish at points accumulating at a point

If a family `A : E → F →L[𝕜] G` of continuous linear maps vanishes at the points `w₀ + t • a` in
the directions `u + t • c` for `t` in a set accumulating at `0`, and `A` is differentiable at `w₀`
with derivative `A'`, then `A w₀` sends `c` to `-A' a u`: the function
`t ↦ A (w₀ + t • a) (u + t • c)` has zeros accumulating at `0`, so its derivative there vanishes.
The points `t = k⁻¹`, `k : ℕ`, are the typical case, and the derivative `A = fderiv 𝕜 g` of a
function `g` with differentiable derivative the typical family.

For `A` on a product `F₁ × F₂` of complex normed spaces, applied to directions `(v, t • T' l)` for
an `ℝ`-linear `T'` and `l` in a set that spans `F₂` over `ℝ`, this shows that `A (b, 0)` vanishes
in the second factor on `T' (I • y) - I • T' y`. This is one ingredient in proving that
the parameter map of a family of complex tori over a ball is an immersion, under the condition that
the derivative of the periods is not `ℂ`-linear in any nonzero direction of the base: torsion
sections that stay constant along a direction `v` of the base make the derivative of the periods
along `v` `ℂ`-linear.

## Main results

* `HasFDerivAt.apply_eq_neg_of_frequently_eq_zero`
* `TauCeti.apply_sub_I_smul_eq_zero_of_frequently_eq_zero`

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

/-- Let `A : E → F →L[𝕜] G` be a family of continuous linear maps with derivative `A'` at `w₀`.
Suppose that, for `t` in a set accumulating at `0`, `A (w₀ + t • a)` vanishes in the direction
`u + t • c`. Then `A w₀` sends `c` to `-A' a u`. For `A = fderiv 𝕜 g` this says that a function
whose derivative vanishes at these points and directions has `fderiv 𝕜 g w₀ c` determined by the
second derivative. -/
theorem HasFDerivAt.apply_eq_neg_of_frequently_eq_zero {𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {A : E → F →L[𝕜] G}
    {A' : E →L[𝕜] F →L[𝕜] G} {w₀ a : E} {u c : F} (hA : HasFDerivAt A A' w₀)
    (h_zero : ∃ᶠ t in 𝓝[≠] (0 : 𝕜), A (w₀ + t • a) (u + t • c) = 0) :
    A w₀ c = -A' a u := by
  -- `δ t` is `A (w₀ + t • a)` in the direction `u + t • c`; its zeros accumulate at `0`, so its
  -- derivative at `0` is zero.
  let δ (t : 𝕜) : G := A (w₀ + t • a) (u + t • c)
  have hδ : HasDerivAt δ (A' a u + A w₀ c) 0 :=
    ((hA.hasLineDerivAt a).clm_apply ((hasFDerivAt_id u).hasLineDerivAt c)).congr_deriv (by simp)
  rw [← add_eq_zero_iff_eq_neg', ← hδ.deriv]
  exact deriv_zero_of_frequently_const h_zero

namespace TauCeti

open Submodule

/-- Let `A : F₁ × F₂ → F₁ × F₂ →L[ℂ] G` be a family of continuous linear maps on a product of
complex normed spaces that is differentiable at `(b, 0)`, let `L ⊆ F₂` span `F₂` over `ℝ`, and let
`T' : F₂ →ₗ[ℝ] F₂` be an `ℝ`-linear map. Suppose that for some `v : F₁` and every `l ∈ L`,
`A (b, t • l)` vanishes in the direction `(v, t • T' l)` for `t` in a set accumulating at `0`. Then
for every `y : F₂`, `A (b, 0)` vanishes on `(0, T' (Complex.I • y) - Complex.I • T' y)`. The
typical family is the derivative `A = fderiv ℂ g` of a function `g : F₁ × F₂ → G`. -/
theorem apply_sub_I_smul_eq_zero_of_frequently_eq_zero {F₁ F₂ G : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {A : F₁ × F₂ → F₁ × F₂ →L[ℂ] G} {b : F₁} (v : F₁)
    (hA : DifferentiableAt ℂ A (b, 0)) {L : Set F₂} (hL : span ℝ L = ⊤) (T' : F₂ →ₗ[ℝ] F₂)
    (h_zero : ∀ l ∈ L, ∃ᶠ t in 𝓝[≠] (0 : ℂ), A (b, t • l) (v, t • T' l) = 0) (y : F₂) :
    A (b, 0) (0, T' (Complex.I • y) - Complex.I • T' y) = 0 := by
  -- `A'` is the derivative of `A` at `(b, 0)`.
  obtain ⟨A', hA'⟩ := hA
  set i : F₂ →L[ℂ] F₁ × F₂ := .inr ℂ F₁ F₂
  have hi (z : F₂) : i z = (0, z) := ContinuousLinearMap.inr_apply z
  -- `A (b, 0)` along `(0, T' y)` is given by the derivative `A'`, linearly in `y`: both sides are
  -- `ℝ`-linear in `y` and agree on the spanning set `L`.
  have hT' (y : F₂) : A (b, 0) (i (T' y)) = -A' (i y) (v, 0) := by
    refine LinearMap.congr_fun (LinearMap.ext_on
      (f := (((A (b, 0)).comp i).toLinearMap.restrictScalars ℝ).comp T')
      (g := -((A'.flip (v, 0)).comp i).toLinearMap.restrictScalars ℝ) hL fun l hl ↦ ?_) y
    refine hA'.apply_eq_neg_of_frequently_eq_zero ((h_zero l hl).mono fun t ht ↦ ?_)
    simpa [hi] using ht
  -- The right side of `hT'` is `ℂ`-linear in `y`.
  rw [← hi]
  simp [hT']

end TauCeti
