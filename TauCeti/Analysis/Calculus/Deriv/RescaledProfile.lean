/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.Comp.Basic
import TauCeti.Analysis.Calculus.Deriv.Mul

/-!
# Time derivatives of rescaled profiles

For a profile `Ψ : E → F` between real topological vector spaces, a fixed point `x : E`, and real
exponents `a` and `b`, the expression `s^a Ψ(s^b x)` is differentiable at each `s ≠ 0` where `Ψ`
has Fréchet derivative `Ψ'` at `y = s^b x`, and its derivative is `s^(a - 1) (a Ψ(y) + b Ψ'(y))`
(`TauCeti.hasDerivAt_rpow_smul_comp_rpow_smul`). The derivative is again of the same form with a
new profile, so iterated time derivatives of self-similar expressions, such as the derivatives of
the heat kernel under parabolic scaling, can be computed by induction. For a profile `φ : ℝ → F` on
the line into a Hausdorff real topological vector space and `y = s^b x`, the second derivative of
`s^a φ(s^b x)` is `s^(a - 2) (a (a - 1) φ(y) + b (2 a + b - 1) y φ'(y) + b² y² φ''(y))`
(`TauCeti.hasDerivAt_deriv_rpow_smul_comp_rpow_mul`). With `b = 1` this is the substitution that
introduces or removes a first-order term in a linear second-order differential equation.
-/

public section

namespace TauCeti

open Filter Real Topology

variable {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module ℝ F] [ContinuousAdd F]
  [ContinuousSMul ℝ F]

/-- The time derivative of a rescaled profile:
`∂ₛ (s^a Ψ(s^b x)) = s^(a - 1) (a Ψ(y) + b Ψ'(y))` with `y = s^b x`, for `s ≠ 0` and `Ψ` with
Fréchet derivative `Ψ'` at `y`. -/
theorem hasDerivAt_rpow_smul_comp_rpow_smul {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] [ContinuousSMul ℝ E] {Ψ : E → F} {Ψ' : E →L[ℝ] F}
    (a b : ℝ) (x : E) {s : ℝ} (hs : s ≠ 0) (hΨ : HasFDerivAt Ψ Ψ' (s ^ b • x)) :
    HasDerivAt (fun s : ℝ => s ^ a • Ψ (s ^ b • x))
      (s ^ (a - 1) • (a • Ψ (s ^ b • x) + b • Ψ' (s ^ b • x))) s := by
  -- Restrict `Ψ` to the line through `x`, so that the inner function is the real power `s^b`.
  have hline : HasFDerivAt (fun t : ℝ => Ψ (t • x))
      (Ψ' ∘L ContinuousLinearMap.toSpanSingleton ℝ x) (s ^ b) :=
    HasFDerivAt.comp_continuousLinearMap (.toSpanSingleton ℝ x) (s ^ b) hΨ
  have h := (hasDerivAt_rpow_const (p := a) (Or.inl hs)).smul_of_tvs
    (hline.comp_hasDerivAt_of_tvs s (hasDerivAt_rpow_const (p := b) (Or.inl hs)))
  have hpow : s ^ a * (b * s ^ (b - 1)) = s ^ (a - 1) * b * s ^ b := by
    rw [rpow_sub_one hs b, rpow_sub_one hs a]
    ring
  convert h using 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul,
    smul_smul, smul_add, hpow]
  module

/-- **The second derivative of a rescaled profile on the line**: with `y = s^b x`,
`∂ₛ² (s^a φ(s^b x)) = s^(a - 2) (a (a - 1) φ(y) + b (2 a + b - 1) y φ'(y) + b² y² φ'')`,
for `s ≠ 0`, `φ` differentiable at `t^b x` near `s`, and `φ'` with derivative `φ''` at `y`. -/
theorem hasDerivAt_deriv_rpow_smul_comp_rpow_mul [T2Space F] {φ : ℝ → F} {φ'' : F} (a b x : ℝ)
    {s : ℝ} (hs : s ≠ 0) (hφ : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ φ (t ^ b * x))
    (hφ' : HasDerivAt (deriv φ) φ'' (s ^ b * x)) :
    HasDerivAt (deriv fun s : ℝ => s ^ a • φ (s ^ b * x))
      (s ^ (a - 2) • ((a * (a - 1)) • φ (s ^ b * x) +
        (b * (2 * a + b - 1) * (s ^ b * x)) • deriv φ (s ^ b * x) +
        (b ^ 2 * (s ^ b * x) ^ 2) • φ'')) s := by
  -- The first derivative is a rescaled profile again, for the profile `a φ(y) + b y φ'(y)`.
  have hev : (deriv fun s : ℝ => s ^ a • φ (s ^ b * x)) =ᶠ[𝓝 s] fun s =>
      s ^ (a - 1) • (fun y => a • φ y + (b * y) • deriv φ y) (s ^ b • x) := by
    filter_upwards [hφ, eventually_ne_nhds hs] with t ht ht0
    simpa only [smul_eq_mul, smul_smul, ContinuousLinearMap.toSpanSingleton_apply] using
      (hasDerivAt_rpow_smul_comp_rpow_smul a b x ht0 ht.hasDerivAt.hasFDerivAt).deriv
  have hprofile : HasDerivAt (fun y => a • φ y + (b * y) • deriv φ y)
      (a • deriv φ (s ^ b * x) + ((b * (s ^ b * x)) • φ'' + (b * 1) • deriv φ (s ^ b * x)))
      (s ^ b * x) := by
    have hp1 : HasDerivAt (fun y => a • φ y) (a • deriv φ (s ^ b * x)) (s ^ b * x) := by
      simpa only [zero_smul, add_zero] using
        (hasDerivAt_const (s ^ b * x) a).smul_of_tvs hφ.self_of_nhds.hasDerivAt
    have hp2 : HasDerivAt (fun y => (b * y) • deriv φ y)
        ((b * (s ^ b * x)) • φ'' + (b * 1) • deriv φ (s ^ b * x)) (s ^ b * x) :=
      ((hasDerivAt_id' (s ^ b * x)).const_mul b).smul_of_tvs hφ'
    simpa only [← ContinuousLinearMap.toSpanSingleton_add,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hp1.hasFDerivAt.fun_add hp2.hasFDerivAt).hasDerivAt
  have h := hasDerivAt_rpow_smul_comp_rpow_smul (a - 1) b x hs hprofile.hasFDerivAt
  convert hasDerivAt_iff_hasFDerivAt.2 (h.hasFDerivAt.congr_of_eventuallyEq hev) using 1
  rw [sub_sub, one_add_one_eq_two, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  module

end TauCeti
