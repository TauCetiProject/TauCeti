/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Time derivatives of rescaled profiles

For a profile `Ψ : E → F`, a fixed point `x : E`, and real exponents `a` and `b`, the expression
`s^a Ψ(s^b x)` is differentiable at each `s ≠ 0` where `Ψ` has Fréchet derivative `Ψ'` at
`y = s^b x`, and its derivative is `s^(a - 1) (a Ψ(y) + b Ψ'(y))`
(`TauCeti.hasDerivAt_rpow_smul_comp_rpow_smul`). The derivative is again of the same form with a
new profile, so iterated time derivatives of self-similar expressions, such as the derivatives of
the heat kernel under parabolic scaling, can be computed by induction. For a profile `φ : ℝ → F` on
the line and `y = s^b x`, the second derivative of `s^a φ(s^b x)` is
`s^(a - 2) (a (a - 1) φ(y) + b (2 a + b - 1) y φ'(y) + b² y² φ''(y))`
(`TauCeti.hasDerivAt_deriv_rpow_smul_comp_rpow_mul`). With `b = 1` this is the substitution that
introduces or removes a first-order term in a linear second-order differential equation.

Rescaling the variable of a profile `φ : 𝕜 → F` by `s`, the function `s ↦ φ(r / s)` has derivative
`-s⁻¹ (r / s) φ'` at each `s ≠ 0` where `φ` has derivative `φ'` at `r / s`
(`HasDerivAt.comp_const_div`). This is the derivative in the radius of a radial cut-off
`φ(‖y - x‖ / s)`.
-/

public section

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

namespace TauCeti

open Filter Real Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative of a rescaled profile:
`∂ₛ (s^a Ψ(s^b x)) = s^(a - 1) (a Ψ(y) + b Ψ'(y))` with `y = s^b x`, for `s ≠ 0` and `Ψ` with
Fréchet derivative `Ψ'` at `y`. -/
theorem hasDerivAt_rpow_smul_comp_rpow_smul {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] {Ψ : E → F} {Ψ' : E →L[ℝ] F}
    (a b : ℝ) (x : E) {s : ℝ} (hs : s ≠ 0) (hΨ : HasFDerivAt Ψ Ψ' (s ^ b • x)) :
    HasDerivAt (fun s : ℝ => s ^ a • Ψ (s ^ b • x))
      (s ^ (a - 1) • (a • Ψ (s ^ b • x) + b • Ψ' (s ^ b • x))) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ a) (a * s ^ (a - 1)) s :=
    hasDerivAt_rpow_const (Or.inl hs)
  have h2 : HasFDerivAt (fun s : ℝ => s ^ b • x)
      (ContinuousLinearMap.toSpanSingleton ℝ ((b * s ^ (b - 1)) • x)) s := by
    simpa only [ContinuousLinearMap.comp_toSpanSingleton, Function.comp_def,
      ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton ℝ x).hasFDerivAt.comp s
        (hasDerivAt_rpow_const (x := s) (p := b) (Or.inl hs)).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => Ψ (s ^ b • x)) (Ψ' ((b * s ^ (b - 1)) • x)) s := by
    simpa only [ContinuousLinearMap.comp_toSpanSingleton, Function.comp_def,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using (hΨ.comp s h2).hasDerivAt
  refine (h1.smul h3).congr_deriv ?_
  have hpow : s ^ a * (b * s ^ (b - 1)) = s ^ (a - 1) * b * s ^ b := by
    rw [rpow_sub_one hs b, rpow_sub_one hs a]
    ring
  simp only [map_smul, smul_smul, smul_add, hpow]
  module

/-- **The second derivative of a rescaled profile on the line**: with `y = s^b x`,
`∂ₛ² (s^a φ(s^b x)) = s^(a - 2) (a (a - 1) φ(y) + b (2 a + b - 1) y φ'(y) + b² y² φ'')`,
for `s ≠ 0`, `φ` differentiable at `t^b x` near `s`, and `φ'` with derivative `φ''` at `y`. -/
theorem hasDerivAt_deriv_rpow_smul_comp_rpow_mul {φ : ℝ → F} {φ'' : F} (a b x : ℝ) {s : ℝ}
    (hs : s ≠ 0) (hφ : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ φ (t ^ b * x))
    (hφ' : HasDerivAt (deriv φ) φ'' (s ^ b * x)) :
    HasDerivAt (deriv fun s : ℝ => s ^ a • φ (s ^ b * x))
      (s ^ (a - 2) • ((a * (a - 1)) • φ (s ^ b * x) +
        (b * (2 * a + b - 1) * (s ^ b * x)) • deriv φ (s ^ b * x) +
        (b ^ 2 * (s ^ b * x) ^ 2) • φ'')) s := by
  -- The first derivative is a rescaled profile again, for the profile `a φ(y) + b y φ'(y)`.
  have hev : (deriv fun s : ℝ => s ^ a • φ (s ^ b * x)) =ᶠ[𝓝 s] fun s =>
      s ^ (a - 1) • (fun y => a • φ y + (b * y) • deriv φ y) (s ^ b • x) := by
    filter_upwards [hφ, eventually_ne_nhds hs] with t ht ht0
    simpa [smul_smul] using
      (hasDerivAt_rpow_smul_comp_rpow_smul a b x ht0 ht.hasDerivAt.hasFDerivAt).deriv
  have hprofile := (hφ.self_of_nhds.hasDerivAt.const_smul a).add
    (((hasDerivAt_id' (s ^ b * x)).const_mul b).smul hφ')
  have h := hasDerivAt_rpow_smul_comp_rpow_smul (a - 1) b x hs hprofile.hasFDerivAt
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [sub_sub, one_add_one_eq_two]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  module

end TauCeti
