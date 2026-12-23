/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Derivatives that vanish along sequences

If the derivative of a function `g` between complex normed spaces vanishes at the points
`w₀ + k⁻¹ • a` in the directions `u + k⁻¹ • c` for all large `k : ℕ`, and the derivative of `g` is
differentiable at `w₀` with derivative `D₂`, then the derivative of `g` at `w₀` sends `c` to
`-D₂ a u`: the function `t ↦ g' (w₀ + t • a) (u + t • c)` has zeros accumulating at `0`, so its
derivative there vanishes.

For `g` analytic on a product `F₁ × F₂`, applied to directions `(v, k⁻¹ • T' l)` for an `ℝ`-linear
`T'` and `l` in a set that spans `F₂` over `ℝ`, this shows that the derivative of `g` in the second
factor vanishes on `T' (I • y) - I • T' y`. This is how one sees that a family of complex tori over
a ball is an immersion: torsion sections that stay constant along the base would make the derivative
of the periods `ℂ`-linear.

## Main results

* `TauCeti.fderiv_apply_eq_neg_of_eventually_eq_zero`
* `TauCeti.fderiv_sub_I_smul_eq_zero_of_eventually_eq_zero`

## Provenance

Written for AbelianSchemesWithThetaStructures 7.6 (a) in the ShortGRH roadmap, after
`fderiv_apply_eq_neg_of_eventually_eq_zero` and `fderiv_sub_I_smul_eq_zero_of_eventually_eq_zero`
in `src/Lib/Shimura/IntegralModel/BallImmersion.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where they are used in
`New.Variety.AnalyticFamily.isHolomorphicImmersionAt_of_holomorphicAt`.
-/

public section

namespace TauCeti

open Filter in
/-- Let `g` be a function between complex normed spaces whose derivative has the derivative `D₂` at
`w₀`. Suppose that, for all large `k`, the derivative of `g` at `w₀ + k⁻¹ • a` vanishes in the
direction `u + k⁻¹ • c`. Then the derivative of `g` at `w₀` sends `c` to `-D₂ a u`. -/
theorem fderiv_apply_eq_neg_of_eventually_eq_zero {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {D₂ : F →L[ℂ] F →L[ℂ] G} {w₀ a u c : F}
    (hD₂ : HasFDerivAt (fderiv ℂ g) D₂ w₀)
    (h_zero : ∀ᶠ k : ℕ in atTop, fderiv ℂ g (w₀ + (k : ℂ)⁻¹ • a) (u + (k : ℂ)⁻¹ • c) = 0) :
    fderiv ℂ g w₀ c = -D₂ a u := by
  -- `δ t` is the derivative of `g` at `w₀ + t • a` in the direction `u + t • c`. It vanishes at
  -- `t = k⁻¹` for large `k`, so its derivative at `0` is zero.
  let δ (t : ℂ) : G := fderiv ℂ g (w₀ + t • a) (u + t • c)
  have hδ : HasDerivAt δ (D₂ a u + fderiv ℂ g w₀ c) 0 :=
    ((hD₂.hasLineDerivAt a).clm_apply ((hasFDerivAt_id u).hasLineDerivAt c)).congr_deriv (by simp)
  -- Otherwise `δ` has no zero in a punctured neighbourhood of `0`.
  by_contra
  have h_ne_seq : ∀ᶠ k : ℕ in atTop, δ (↑k)⁻¹ ≠ 0 :=
    tendsto_natCast_atTop_cobounded
      (tendsto_inv₀_cobounded' (hδ.eventually_ne (by rwa [Ne, add_eq_zero_iff_eq_neg'])))
  exact h_zero.frequently h_ne_seq

open Filter Submodule in
/-- Let `g : F₁ × F₂ → ℂ` be analytic at `(b, 0)` on a product of complex normed spaces, let
`L ⊆ F₂` span `F₂` over `ℝ`, and let `T' : F₂ →ₗ[ℝ] F₂` be an `ℝ`-linear map. Suppose that for some
`v : F₁` and every `l ∈ L`, the derivative of `g` at `(b, k⁻¹ • l)` in the direction
`(v, k⁻¹ • T' l)` vanishes for all large `k : ℕ`. Then for every `y : F₂`, the derivative of `g` at
`(b, 0)` vanishes on `(0, T' (Complex.I • y) - Complex.I • T' y)`. -/
theorem fderiv_sub_I_smul_eq_zero_of_eventually_eq_zero {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {g : F₁ × F₂ → ℂ} {b : F₁} (v : F₁) (h_analytic : AnalyticAt ℂ g (b, 0))
    {L : Set F₂} (hL : span ℝ L = ⊤) (T' : F₂ →ₗ[ℝ] F₂)
    (h_zero : ∀ l ∈ L, ∀ᶠ k : ℕ in atTop,
      fderiv ℂ g (b, (k : ℂ)⁻¹ • l) (v, (k : ℂ)⁻¹ • T' l) = 0)
    (y : F₂) :
    fderiv ℂ g (b, 0) (0, T' (Complex.I • y) - Complex.I • T' y) = 0 := by
  -- `D₂` is the second derivative of `g` at `(b, 0)`.
  obtain ⟨D₂, hD₂⟩ := h_analytic.fderiv.differentiableAt
  set i : F₂ →L[ℂ] F₁ × F₂ := .inr ℂ F₁ F₂
  -- The derivative of `g` along `(0, T' y)` is given by the second derivative `D₂`, linearly in
  -- `y`.
  have h_fderiv_T'_eq (y : F₂) :
      fderiv ℂ g (b, 0) (i (T' y)) = -D₂ (i y) (v, 0) := by
    -- Both sides are real-linear in `y`, and `L` spans.
    have h_span : y ∈ span ℝ L := hL.symm ▸ mem_top
    induction h_span using span_induction with
    | mem l hl =>
      refine fderiv_apply_eq_neg_of_eventually_eq_zero hD₂ ?_
      simpa [i] using h_zero l hl
    | zero => simp
    | add y y' _ _ hy hy' =>
      simp only [map_add, add_apply, neg_add, hy, hy']
    | smul a y _ hy =>
      simp [hy]
  -- The right side of `h_fderiv_T'_eq` is `ℂ`-linear in `y`.
  change fderiv ℂ g (b, 0) (i (T' (Complex.I • y) - Complex.I • T' y)) = 0
  simp [h_fderiv_T'_eq]

end TauCeti
