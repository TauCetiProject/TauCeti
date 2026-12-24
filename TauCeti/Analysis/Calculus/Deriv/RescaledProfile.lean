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
`s^(-a) Ψ(s^b x)` is differentiable at each `s > 0` where `Ψ` is differentiable at `y = s^b x`,
and its derivative is `s^(-(a + 1)) (-a Ψ(y) + b DΨ(y) y)`. The derivative is again of the same
form with a new profile, so iterated time derivatives of self-similar expressions, such as the
derivatives of the heat kernel under parabolic scaling, can be computed by induction. For a profile
`φ : ℝ → F` on the line and `y = s^b x`, the second derivative of `s^(-a) φ(s^b x)` is
`s^(-(a + 2)) (a (a + 1) φ(y) + b (b - 2 a - 1) y φ'(y) + b² y² φ''(y))`
(`TauCeti.hasDerivAt_deriv_rpow_smul_comp_rpow_mul`). With `b = 1` this is the substitution that
introduces or removes a first-order term in a linear second-order differential equation.

Rescaling the variable of a profile `φ : ℝ → F` by `s`, the function `s ↦ φ(r / s)` has derivative
`-s⁻¹ (r / s) φ'(r / s)` at each `s ≠ 0` where `φ` is differentiable at `r / s`
(`DifferentiableAt.hasDerivAt_comp_const_div`). This is the derivative in the radius of a radial
cut-off `φ(‖y - x‖ / s)`.
-/

public section

namespace TauCeti

open Filter Real Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time derivative of a rescaled profile:
`∂ₛ (s^(-a) Ψ(s^b x)) = s^(-(a + 1)) (-a Ψ(y) + b DΨ(y) y)` with `y = s^b x`, provided `Ψ` is
differentiable at `y`. -/
theorem hasDerivAt_rpow_smul_comp_rpow_smul {Ψ : E → F} (a b : ℝ) (x : E) {s : ℝ} (hs : 0 < s)
    (hΨ : DifferentiableAt ℝ Ψ (s ^ b • x)) :
    HasDerivAt (fun s : ℝ => s ^ (-a) • Ψ (s ^ b • x))
      (s ^ (-(a + 1)) • (-a • Ψ (s ^ b • x) + b • fderiv ℝ Ψ (s ^ b • x) (s ^ b • x))) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ (-a)) (-a * s ^ (-a - 1)) s :=
    hasDerivAt_rpow_const (Or.inl hs.ne')
  have h2 : HasDerivAt (fun s : ℝ => s ^ b • x) ((b * s ^ (b - 1)) • x) s :=
    (hasDerivAt_rpow_const (Or.inl hs.ne')).smul_const x
  have h3 : HasDerivAt (fun s : ℝ => Ψ (s ^ b • x))
      (fderiv ℝ Ψ (s ^ b • x) ((b * s ^ (b - 1)) • x)) s :=
    hΨ.hasFDerivAt.comp_hasDerivAt s h2
  convert h1.smul h3 using 1
  -- Collect the powers of `s`: `s^(-a) s^(b-1) = s^(-(a+1)) s^b`.
  have hpow : s ^ (-a) * s ^ (b - 1) = s ^ (-(a + 1)) * s ^ b := by
    rw [← rpow_add hs, ← rpow_add hs]
    ring_nf
  have hpow' : s ^ (-a - 1) = s ^ (-(a + 1)) := by ring_nf
  simp only [map_smul, smul_smul, smul_add, hpow']
  have hcoeff : s ^ (-a) * (b * s ^ (b - 1)) = s ^ (-(a + 1)) * b * s ^ b := by
    linear_combination b * hpow
  rw [hcoeff]
  module

/-- **The second derivative of a rescaled profile on the line**: with `y = s^b x`,
`∂ₛ² (s^(-a) φ(s^b x)) = s^(-(a + 2)) (a (a + 1) φ(y) + b (b - 2 a - 1) y φ'(y) + b² y² φ''(y))`,
provided `φ` is differentiable near `y` and `φ'` is differentiable at `y`. -/
theorem hasDerivAt_deriv_rpow_smul_comp_rpow_mul {φ : ℝ → F} (a b x : ℝ) {s : ℝ} (hs : 0 < s)
    (hφ : ∀ᶠ y in 𝓝 (s ^ b * x), DifferentiableAt ℝ φ y)
    (hφ' : DifferentiableAt ℝ (deriv φ) (s ^ b * x)) :
    HasDerivAt (deriv fun s : ℝ => s ^ (-a) • φ (s ^ b * x))
      (s ^ (-(a + 2)) • ((a * (a + 1)) • φ (s ^ b * x) +
        (b * (b - 2 * a - 1) * (s ^ b * x)) • deriv φ (s ^ b * x) +
        (b ^ 2 * (s ^ b * x) ^ 2) • deriv (deriv φ) (s ^ b * x))) s := by
  -- The first derivative is a rescaled profile again, for the profile `-a φ(y) + b y φ'(y)`.
  have hev : (deriv fun s : ℝ => s ^ (-a) • φ (s ^ b * x)) =ᶠ[𝓝 s] fun s =>
      s ^ (-(a + 1)) • (fun y => -a • φ y + (b * y) • deriv φ y) (s ^ b • x) := by
    have hcont : ContinuousAt (fun s : ℝ => s ^ b * x) s :=
      (Real.continuousAt_rpow_const s b (Or.inl hs.ne')).mul continuousAt_const
    filter_upwards [hcont.eventually hφ, eventually_gt_nhds hs] with t ht ht0
    simpa [mul_smul] using (hasDerivAt_rpow_smul_comp_rpow_smul a b x ht0 ht).deriv
  have hprofile := (hφ.self_of_nhds.hasDerivAt.const_smul (-a)).add
    (((hasDerivAt_id' (s ^ b * x)).const_mul b).smul hφ'.hasDerivAt)
  have h := hasDerivAt_rpow_smul_comp_rpow_smul (a + 1) b x hs hprofile.differentiableAt
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [fderiv_eq_smul_deriv, smul_eq_mul (s ^ b) x, hprofile.deriv,
    show -(a + 1 + 1) = -(a + 2) by ring]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply']
  module

/-- The derivative in `s` of `φ(r / s)` is `-s⁻¹ (r / s) φ'(r / s)`, for `s ≠ 0` and `φ`
differentiable at `r / s`. -/
theorem _root_.DifferentiableAt.hasDerivAt_comp_const_div {φ : ℝ → F} {r s : ℝ}
    (hφ : DifferentiableAt ℝ φ (r / s)) (hs : s ≠ 0) :
    HasDerivAt (fun s ↦ φ (r / s)) ((-(s⁻¹ * (r / s))) • deriv φ (r / s)) s := by
  have h := hφ.hasDerivAt.scomp s ((hasDerivAt_inv hs).const_mul r)
  convert h using 1
  · ext s
    simp [div_eq_mul_inv]
  · congr 1
    field_simp

end TauCeti
