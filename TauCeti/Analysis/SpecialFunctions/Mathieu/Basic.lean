/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Mathieu's equation and the modified Mathieu equation

Mathieu's equation is `w'' + (a - 2q cos 2z) w = 0` (DLMF 28.2.1) and the modified Mathieu
equation is `w'' - (a - 2q cosh 2z) w = 0` (DLMF 28.20.1), for complex parameters `a`, `q`. Their
coefficients are entire, so every solution is entire; the predicates of this file ask for an entire
solution on all of `ℂ`.

## Main definitions

* `TauCeti.IsMathieuSolution a q w`: `w` is an entire solution of Mathieu's equation.
* `TauCeti.IsModifiedMathieuSolution a q w`: `w` is an entire solution of the modified equation.

## Main results

* `TauCeti.isModifiedMathieuSolution_comp_mul_I_iff`: `z ↦ w (i z)` solves the modified equation
  if and only if `w` solves Mathieu's equation.
* `TauCeti.mathieu_sin_sq_form`: with `ζ = sin² z`, Mathieu's equation becomes the algebraic form
  `ζ (1 - ζ) u'' + ½ (1 - 2ζ) u' + ¼ (a - 2q (1 - 2ζ)) u = 0` (DLMF 28.2.2).
* `TauCeti.mathieu_cos_form`: with `ζ = cos z`, it becomes
  `(1 - ζ²) u'' - ζ u' + (a + 2q - 4qζ²) u = 0` (DLMF 28.2.3).
* `TauCeti.modifiedMathieu_cosh_form`: with `ζ = cosh z`, the modified equation becomes
  `(ζ² - 1) u'' + ζ u' + (4qζ² - 2q - a) u = 0` (DLMF 28.20.2).

The algebraic forms are stated for `u = w ∘ g`, where `g` is a holomorphic inverse of the change
of variables `h` (`sin²`, `cos` or `cosh`) on an open set. Differentiating `h ∘ g = id` once and
twice expresses `g'` and `g''` through the derivatives of `h`, and the chain rule
`u'' = w''(g) g'² + w'(g) g''` then turns the equation for `w` into the one for `u`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §19.1, p. 406, and §19.5, p. 417.
* N. M. Temme, *Special Functions*, Wiley, 1996, §10.2.3, pp. 263–264.
* *NIST Digital Library of Mathematical Functions*, equations 28.2.1–28.2.3 and 28.20.1–28.20.2.

The computation of the algebraic forms follows lean-DLMF, `DLMF/Mathieu/Basic/Properties.lean`
(`DLMF.Mathieu.algebraic_form_sin_sq`, `DLMF.Mathieu.algebraic_form_cos`), which treats the
composition in the other direction, `z ↦ W (sin² z)`.
-/

@[expose] public section

open Complex Filter Topology

namespace TauCeti

/-- `w` is an entire solution of Mathieu's equation `w'' + (a - 2q cos 2z) w = 0`
(DLMF 28.2.1). -/
def IsMathieuSolution (a q : ℂ) (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∀ z, deriv (deriv w) z + (a - 2 * q * Complex.cos (2 * z)) * w z = 0

/-- `w` is an entire solution of the modified Mathieu equation `w'' - (a - 2q cosh 2z) w = 0`
(DLMF 28.20.1). -/
def IsModifiedMathieuSolution (a q : ℂ) (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∀ z, deriv (deriv w) z - (a - 2 * q * Complex.cosh (2 * z)) * w z = 0

variable {a q : ℂ} {w : ℂ → ℂ}

/-- If `w` solves Mathieu's equation, then `z ↦ w (i z)` solves the modified equation. -/
theorem IsMathieuSolution.isModifiedMathieuSolution_comp_mul_I (hw : IsMathieuSolution a q w) :
    IsModifiedMathieuSolution a q fun z ↦ w (I * z) := by
  refine ⟨hw.1.comp (differentiable_id.const_mul I), fun z ↦ ?_⟩
  have h := hw.2 (I * z)
  rw [show 2 * (I * z) = 2 * z * I by ring, cos_mul_I] at h
  rw [deriv_deriv_comp_mul_left, I_sq, smul_eq_mul]
  linear_combination -h

/-- If `v` solves the modified Mathieu equation, then `z ↦ v (-i z)` solves Mathieu's
equation. -/
theorem IsModifiedMathieuSolution.isMathieuSolution_comp_neg_mul_I {v : ℂ → ℂ}
    (hv : IsModifiedMathieuSolution a q v) : IsMathieuSolution a q fun z ↦ v (-I * z) := by
  refine ⟨hv.1.comp (differentiable_id.const_mul (-I)), fun z ↦ ?_⟩
  have h := hv.2 (-I * z)
  rw [show 2 * (-I * z) = -(2 * z * I) by ring, cosh_neg, cosh_mul_I] at h
  rw [deriv_deriv_comp_mul_left, neg_sq, I_sq, smul_eq_mul]
  linear_combination -h

/-- `z ↦ w (i z)` solves the modified Mathieu equation if and only if `w` solves Mathieu's
equation. -/
theorem isModifiedMathieuSolution_comp_mul_I_iff :
    IsModifiedMathieuSolution a q (fun z ↦ w (I * z)) ↔ IsMathieuSolution a q w := by
  refine ⟨fun h ↦ ?_, IsMathieuSolution.isModifiedMathieuSolution_comp_mul_I⟩
  have h' := h.isMathieuSolution_comp_neg_mul_I
  have hw : (fun z ↦ w (I * (-I * z))) = w := by
    ext z
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rwa [hw] at h'

/-- **The algebraic form in `ζ = sin² z`** (DLMF 28.2.2). If `w` solves Mathieu's equation and `g`
is a holomorphic inverse of `z ↦ sin² z` on an open set `U`, then `u = w ∘ g` solves
`ζ (1 - ζ) u'' + ½ (1 - 2ζ) u' + ¼ (a - 2q (1 - 2ζ)) u = 0` on `U`. -/
theorem mathieu_sin_sq_form (hw : IsMathieuSolution a q w) {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hgU : ∀ ζ ∈ U, Complex.sin (g ζ) ^ 2 = ζ) (ζ : ℂ)
    (hζ : ζ ∈ U) :
    ζ * (1 - ζ) * deriv (deriv (w ∘ g)) ζ + (1 - 2 * ζ) / 2 * deriv (w ∘ g) ζ +
      (a - 2 * q * (1 - 2 * ζ)) / 4 * (w ∘ g) ζ = 0 := by
  have hga : AnalyticAt ℂ g ζ := hg.analyticAt (hU.mem_nhds hζ)
  -- The chain rule to second order for an entire outer function.
  have key : ∀ f : ℂ → ℂ, Differentiable ℂ f →
      deriv (f ∘ g) ζ = deriv f (g ζ) * deriv g ζ ∧ deriv (deriv (f ∘ g)) ζ =
        deriv (deriv f) (g ζ) * deriv g ζ ^ 2 + deriv f (g ζ) * deriv (deriv g) ζ :=
    fun f hf ↦ ⟨deriv_comp ζ (hf _) hga.differentiableAt, by
      have h := iteratedDeriv_two_comp (hf.contDiff (n := 2)).contDiffAt hga.contDiffAt
      rw [fderiv_fderiv_apply_eq_smul_iteratedDeriv] at h
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul, fderiv_eq_smul_deriv] at h
      linear_combination h⟩
  -- Differentiating `sin² ∘ g = id` once and twice.
  have hid : (fun z ↦ Complex.sin z ^ 2) ∘ g =ᶠ[𝓝 ζ] id :=
    eventually_of_mem (hU.mem_nhds hζ) hgU
  have hd₁ : deriv (fun z ↦ Complex.sin z ^ 2) = fun z ↦ 2 * Complex.sin z * Complex.cos z :=
    funext fun z ↦ by rw [((hasDerivAt_sin z).fun_pow 2).deriv]; ring
  have hd₂ : deriv (fun z ↦ 2 * Complex.sin z * Complex.cos z) (g ζ) =
      2 * Complex.cos (g ζ) ^ 2 - 2 * Complex.sin (g ζ) ^ 2 := by
    rw [(((hasDerivAt_sin (g ζ)).const_mul 2).fun_mul (hasDerivAt_cos (g ζ))).deriv]; ring
  obtain ⟨h₁, h₂⟩ := key (fun z ↦ Complex.sin z ^ 2) (by fun_prop)
  rw [hid.deriv_eq, hd₁] at h₁
  rw [hid.deriv.deriv_eq, hd₁, hd₂] at h₂
  simp only [deriv_id', deriv_const'] at h₁ h₂
  obtain ⟨hu₁, hu₂⟩ := key w hw.1
  have E := hw.2 (g ζ)
  have hc := Complex.cos_two_mul (g ζ)
  have P := Complex.sin_sq_add_cos_sq (g ζ)
  have hS := hgU ζ hζ
  rw [hu₁, hu₂, Function.comp_apply]
  clear key hid hd₁ hd₂ hu₁ hu₂
  generalize deriv g ζ = p, deriv (deriv g) ζ = r, g ζ = y at *
  generalize Complex.sin y = S, Complex.cos y = C at *
  subst hS
  have k₁ : S ^ 2 * C ^ 2 * p ^ 2 = 1 / 4 := by linear_combination -(2 * S * C * p + 1) / 4 * h₁
  have k₂ : S ^ 2 * C ^ 2 * r = -(C ^ 2 - S ^ 2) * p / 2 := by
    linear_combination -(S * C / 2) * h₂ + (C ^ 2 - S ^ 2) * p / 2 * h₁
  linear_combination E / 4 + deriv (deriv w) y * k₁ + deriv w y * k₂ +
    (q * w y - S ^ 2 * (deriv (deriv w) y * p ^ 2 + deriv w y * r) - deriv w y * p / 2) * P +
    q * w y / 2 * hc

/-- **The algebraic form in `ζ = cos z`** (DLMF 28.2.3). If `w` solves Mathieu's equation and `g`
is a holomorphic inverse of `cos` on an open set `U`, then `u = w ∘ g` solves
`(1 - ζ²) u'' - ζ u' + (a + 2q - 4qζ²) u = 0` on `U`. -/
theorem mathieu_cos_form (hw : IsMathieuSolution a q w) {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hgU : ∀ ζ ∈ U, Complex.cos (g ζ) = ζ) (ζ : ℂ) (hζ : ζ ∈ U) :
    (1 - ζ ^ 2) * deriv (deriv (w ∘ g)) ζ - ζ * deriv (w ∘ g) ζ +
      (a + 2 * q - 4 * q * ζ ^ 2) * (w ∘ g) ζ = 0 := by
  have hga : AnalyticAt ℂ g ζ := hg.analyticAt (hU.mem_nhds hζ)
  -- The chain rule to second order for an entire outer function.
  have key : ∀ f : ℂ → ℂ, Differentiable ℂ f →
      deriv (f ∘ g) ζ = deriv f (g ζ) * deriv g ζ ∧ deriv (deriv (f ∘ g)) ζ =
        deriv (deriv f) (g ζ) * deriv g ζ ^ 2 + deriv f (g ζ) * deriv (deriv g) ζ :=
    fun f hf ↦ ⟨deriv_comp ζ (hf _) hga.differentiableAt, by
      have h := iteratedDeriv_two_comp (hf.contDiff (n := 2)).contDiffAt hga.contDiffAt
      rw [fderiv_fderiv_apply_eq_smul_iteratedDeriv] at h
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul, fderiv_eq_smul_deriv] at h
      linear_combination h⟩
  -- Differentiating `cos ∘ g = id` once and twice.
  have hid : Complex.cos ∘ g =ᶠ[𝓝 ζ] id := eventually_of_mem (hU.mem_nhds hζ) hgU
  obtain ⟨h₁, h₂⟩ := key Complex.cos differentiable_cos
  rw [hid.deriv_eq, Complex.deriv_cos'] at h₁
  rw [hid.deriv.deriv_eq, Complex.deriv_cos', (hasDerivAt_sin (g ζ)).fun_neg.deriv] at h₂
  simp only [deriv_id', deriv_const'] at h₁ h₂
  obtain ⟨hu₁, hu₂⟩ := key w hw.1
  have E := hw.2 (g ζ)
  have hc := Complex.cos_two_mul (g ζ)
  have P := Complex.sin_sq_add_cos_sq (g ζ)
  have hS := hgU ζ hζ
  rw [hu₁, hu₂, Function.comp_apply]
  clear key hid hu₁ hu₂
  generalize deriv g ζ = p, deriv (deriv g) ζ = r, g ζ = y at *
  generalize Complex.sin y = S, Complex.cos y = C at *
  subst hS
  have k₁ : S ^ 2 * p ^ 2 = 1 := by linear_combination (S * p - 1) * h₁
  have k₂ : S ^ 2 * r = C * p := by linear_combination S * h₂ - C * p * h₁
  linear_combination E + 2 * q * w y * hc + deriv (deriv w) y * k₁ + deriv w y * k₂ -
    (deriv (deriv w) y * p ^ 2 + deriv w y * r) * P

/-- **The algebraic form of the modified equation in `ζ = cosh z`** (DLMF 28.20.2). If `w` solves
the modified Mathieu equation and `g` is a holomorphic inverse of `cosh` on an open set `U`, then
`u = w ∘ g` solves `(ζ² - 1) u'' + ζ u' + (4qζ² - 2q - a) u = 0` on `U`. -/
theorem modifiedMathieu_cosh_form (hw : IsModifiedMathieuSolution a q w) {U : Set ℂ}
    (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hgU : ∀ ζ ∈ U, Complex.cosh (g ζ) = ζ) (ζ : ℂ) (hζ : ζ ∈ U) :
    (ζ ^ 2 - 1) * deriv (deriv (w ∘ g)) ζ + ζ * deriv (w ∘ g) ζ +
      (4 * q * ζ ^ 2 - 2 * q - a) * (w ∘ g) ζ = 0 := by
  have hga : AnalyticAt ℂ g ζ := hg.analyticAt (hU.mem_nhds hζ)
  -- The chain rule to second order for an entire outer function.
  have key : ∀ f : ℂ → ℂ, Differentiable ℂ f →
      deriv (f ∘ g) ζ = deriv f (g ζ) * deriv g ζ ∧ deriv (deriv (f ∘ g)) ζ =
        deriv (deriv f) (g ζ) * deriv g ζ ^ 2 + deriv f (g ζ) * deriv (deriv g) ζ :=
    fun f hf ↦ ⟨deriv_comp ζ (hf _) hga.differentiableAt, by
      have h := iteratedDeriv_two_comp (hf.contDiff (n := 2)).contDiffAt hga.contDiffAt
      rw [fderiv_fderiv_apply_eq_smul_iteratedDeriv] at h
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul, fderiv_eq_smul_deriv] at h
      linear_combination h⟩
  -- Differentiating `cosh ∘ g = id` once and twice.
  have hid : Complex.cosh ∘ g =ᶠ[𝓝 ζ] id := eventually_of_mem (hU.mem_nhds hζ) hgU
  obtain ⟨h₁, h₂⟩ := key Complex.cosh Complex.differentiable_cosh
  rw [hid.deriv_eq, Complex.deriv_cosh] at h₁
  rw [hid.deriv.deriv_eq, Complex.deriv_cosh, Complex.deriv_sinh] at h₂
  simp only [deriv_id', deriv_const'] at h₁ h₂
  obtain ⟨hu₁, hu₂⟩ := key w hw.1
  have E := hw.2 (g ζ)
  have hc := Complex.cosh_two_mul (g ζ)
  have P := Complex.cosh_sq_sub_sinh_sq (g ζ)
  have hS := hgU ζ hζ
  rw [hu₁, hu₂, Function.comp_apply]
  clear key hid hu₁ hu₂
  generalize deriv g ζ = p, deriv (deriv g) ζ = r, g ζ = y at *
  generalize Complex.sinh y = S, Complex.cosh y = C at *
  subst hS
  have k₁ : S ^ 2 * p ^ 2 = 1 := by linear_combination -(S * p + 1) * h₁
  have k₂ : S ^ 2 * r = -C * p := by linear_combination -S * h₂ + C * p * h₁
  linear_combination E - 2 * q * w y * hc + 2 * q * w y * P + deriv (deriv w) y * k₁ +
    deriv w y * k₂ + (deriv (deriv w) y * p ^ 2 + deriv w y * r) * P

end TauCeti
