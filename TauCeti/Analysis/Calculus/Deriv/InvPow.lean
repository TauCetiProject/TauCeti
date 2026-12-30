/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Derivatives of inverse natural powers and of precomposition by inversion

Away from the origin, `y ↦ y⁻¹ ^ k` has derivative `-k x⁻¹ ^ (k + 1)` at `x`
(`TauCeti.hasDerivAt_inv_pow`). This is Mathlib's chain rule for `(y⁻¹) ^ k` with the derivative
written as a single inverse power, the form in which iterated derivatives of `t⁻¹ ^ k` stay in
the span of inverse powers. It also gives the derivative of `y ↦ u y⁻¹` at `x ≠ 0`
(`TauCeti.deriv_comp_inv`), and for a profile `φ : 𝕜 → F` into a topological vector space, the
derivative `-s⁻¹ (r / s) φ'` of `s ↦ φ(r / s)` at `s ≠ 0` (`HasDerivAt.comp_const_div`).
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- For `x ≠ 0`, the derivative of `y ↦ y⁻¹ ^ k` at `x` is `-k x⁻¹ ^ (k + 1)`. -/
theorem hasDerivAt_inv_pow (k : ℕ) {x : 𝕜} (hx : x ≠ 0) :
    HasDerivAt (fun y : 𝕜 => y⁻¹ ^ k) (-(k : 𝕜) * x⁻¹ ^ (k + 1)) x := by
  convert (hasDerivAt_inv hx).fun_pow k using 1
  rcases k with - | k
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [← inv_pow]
    ring

/-- For `x ≠ 0`, the derivative of `y ↦ u y⁻¹` at `x` is `-(x ^ 2)⁻¹` times the derivative of `u`
at `x⁻¹`, also when `u` is not differentiable at `x⁻¹`, where both derivatives are `0`. -/
theorem deriv_comp_inv (u : 𝕜 → F) {x : 𝕜} (hx : x ≠ 0) :
    deriv (fun y ↦ u y⁻¹) x = (-(x ^ 2)⁻¹) • deriv u x⁻¹ := by
  rw [← fderiv_apply_one_eq_deriv, fderiv_comp_inv_apply (𝕜 := 𝕜) hx, mul_one,
    fderiv_eq_smul_deriv]

end TauCeti

/-- The derivative in `s` of `φ(r / s)` is `-s⁻¹ (r / s) φ'`, for `s ≠ 0` and `φ` with derivative
`φ'` at `r / s`. -/
theorem HasDerivAt.comp_const_div {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    {φ : 𝕜 → F} {φ' : F} {r s : 𝕜}
    (hφ : HasDerivAt φ φ' (r / s)) (hs : s ≠ 0) :
    HasDerivAt (fun s ↦ φ (r / s)) ((-(s⁻¹ * (r / s))) • φ') s := by
  have hdiv : HasDerivAt (fun y ↦ r / y) (-(s⁻¹ * (r / s))) s := by
    refine ((hasDerivAt_const s r).div (hasDerivAt_id' s) hs).congr_deriv ?_
    field_simp
    ring
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hφ.hasFDerivAt.comp s hdiv.hasFDerivAt).hasDerivAt
