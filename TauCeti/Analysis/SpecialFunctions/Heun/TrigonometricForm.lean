/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The trigonometric and Jacobi forms of Heun's equation

Under the substitutions `z = sin² θ` and `z = sn²(ζ, k)`, Heun's equation (DLMF 31.2.1) becomes
an equation in `θ` with trigonometric coefficients (DLMF 31.2.5–31.2.6) and an equation in `ζ`
with Jacobian elliptic coefficients (DLMF 31.2.7–31.2.8). Each is the second-order chain rule,
`(w ∘ φ)'' = φ'² w''(φ) + φ'' w'(φ)`, followed by the identity `cos² = 1 - sin²` (respectively
`cn² = 1 - sn²` and `dn² = 1 - k² sn²`).

## Main results

* `TauCeti.IsHeunSolutionOn.deriv_deriv_comp`: for a solution `w` of Heun's equation on a
  neighborhood of `φ t` and a map `φ` that is differentiable near `t` with `φ'` differentiable at
  `t`, the second derivative of `w ∘ φ` at `t` is `φ'' w' - φ'² (P w' + Q w)`, with `P` and `Q`
  the coefficients of Heun's equation at `φ t`.
* `TauCeti.heun_trigonometric_form`: if `w` solves Heun's equation near `sin² θ` and
  `sin θ ≠ 0`, `cos θ ≠ 0`, then `W(θ) = w(sin² θ)` satisfies
  `W'' + ((2γ - 1) cot θ - (2δ - 1) tan θ - ε sin 2θ/(a - sin² θ)) W'`
  `+ 4(αβ sin² θ - q)/(a - sin² θ) W = 0` at `θ` (DLMF 31.2.6). At a point where
  `sin² θ = a` the two terms with the denominator `a - sin² θ` are `0` by Lean's convention
  `x / 0 = 0`, and the equation still holds there, because Heun's equation at `z = a` is
  read with the same convention.
* `TauCeti.heun_jacobi_form`: for a real modulus `k ≠ 0` with `k² < 1` and `a = k⁻²`, if `w`
  solves Heun's equation near `sn²(ζ, k)` and `sn(ζ, k) ≠ 0`, `cn(ζ, k) ≠ 0`, then
  `W(ζ) = w(sn²(ζ, k))` satisfies
  `W'' + ((2γ - 1) cn dn/sn - (2δ - 1) sn dn/cn - (2ε - 1) k² sn cn/dn) W'`
  `+ 4k²(αβ sn² - q) W = 0` at `ζ` (DLMF 31.2.8); this covers every `ζ ∈ (0, K(k))`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A, §2.4,
  (2.4.19)–(2.4.20), pp. 21–24.
* *NIST Digital Library of Mathematical Functions*, equations 31.2.5–31.2.8.

The trigonometric form is adapted from `DLMF.Heun.heun_trigonometricForm` in B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Heun/Basic/Equation.lean`, restated
pointwise.
-/

open Filter Complex
open scoped Topology

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiDn)

variable {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}

/-- **Change of the independent variable in Heun's equation.** Let `w` solve Heun's equation on
a neighborhood of `φ t`, where `φ` is differentiable near `t` (over a field `𝕜` acting on `ℂ`)
and `φ'` is differentiable at `t`. Then the second derivative of `w ∘ φ` at `t` is
`φ''(t) w'(z) - φ'(t)² (P(z) w'(z) + Q(z) w(z))` with `z = φ t`, where
`P(z) = γ/z + δ/(z - 1) + ε/(z - a)` and `Q(z) = (αβz - q)/(z(z - 1)(z - a))` are the
coefficients of Heun's equation (read with `x / 0 = 0` at the singular points). -/
public theorem IsHeunSolutionOn.deriv_deriv_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {φ : 𝕜 → ℂ} {t : 𝕜} (hw : IsHeunSolutionOn a q α β γ δ w U)
    (hU : U ∈ 𝓝 (φ t)) (hφ : ∀ᶠ s in 𝓝 t, DifferentiableAt 𝕜 φ s)
    (hφ' : DifferentiableAt 𝕜 (deriv φ) t) :
    deriv (deriv fun s ↦ w (φ s)) t = deriv (deriv φ) t * deriv w (φ t) -
      deriv φ t ^ 2 * ((γ / φ t + δ / (φ t - 1) + heunEps α β γ δ / (φ t - a)) * deriv w (φ t)
        + (α * β * φ t - q) / (φ t * (φ t - 1) * (φ t - a)) * w (φ t)) := by
  have han := hw.differentiableOn.analyticAt hU
  have hchain := hasDerivAt_deriv_comp hφ
    ((hφ.self_of_nhds.continuousAt.eventually han.eventually_analyticAt).mono
      fun _ hs ↦ hs.differentiableAt) hφ' han.deriv.differentiableAt
  rw [hchain.deriv, smul_eq_mul, smul_eq_mul]
  linear_combination deriv φ t ^ 2 * hw.eq (mem_of_mem_nhds hU)

/-- **The trigonometric form of Heun's equation** (DLMF 31.2.5–31.2.6; Ronveaux Part A,
(2.4.19)–(2.4.20)). If `w` solves Heun's equation on a neighborhood of `sin² θ`, with
`sin θ ≠ 0` and `cos θ ≠ 0`, then `W(θ) = w(sin² θ)` satisfies
`W'' + ((2γ - 1) cot θ - (2δ - 1) tan θ - ε sin 2θ/(a - sin² θ)) W'`
`+ 4(αβ sin² θ - q)/(a - sin² θ) W = 0` at `θ`, where `ε = α + β + 1 - γ - δ`. When
`sin² θ = a`, both sides of the computation use `x / 0 = 0` (here and in Heun's equation at
`z = a`), and the identity still holds. -/
public theorem heun_trigonometric_form {θ : ℂ} (hU : U ∈ 𝓝 (sin θ ^ 2))
    (hw : IsHeunSolutionOn a q α β γ δ w U) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) :
    let W := fun θ : ℂ ↦ w (sin θ ^ 2)
    deriv (deriv W) θ
      + ((2 * γ - 1) * (cos θ / sin θ) - (2 * δ - 1) * (sin θ / cos θ)
        - heunEps α β γ δ * sin (2 * θ) / (a - sin θ ^ 2)) * deriv W θ
      + 4 * (α * β * sin θ ^ 2 - q) / (a - sin θ ^ 2) * W θ = 0 := by
  intro W
  have hφ (θ : ℂ) : HasDerivAt (fun θ ↦ sin θ ^ 2) (2 * sin θ * cos θ) θ := by
    simpa using (hasDerivAt_sin θ).fun_pow 2
  have hφd : deriv (fun θ : ℂ ↦ sin θ ^ 2) = fun θ ↦ 2 * sin θ * cos θ :=
    funext fun θ ↦ (hφ θ).deriv
  have hφ' : HasDerivAt (fun θ ↦ 2 * sin θ * cos θ) (2 * (cos θ ^ 2 - sin θ ^ 2)) θ := by
    convert ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).const_mul 2 using 1
    · exact funext fun θ ↦ mul_assoc _ _ _
    · ring
  have h2 := hw.deriv_deriv_comp (φ := fun θ ↦ sin θ ^ 2) hU
    (.of_forall fun θ ↦ (hφ θ).differentiableAt) (hφd ▸ hφ'.differentiableAt)
  rw [hφd, hφ'.deriv] at h2
  have h1 : deriv W θ = 2 * sin θ * cos θ * deriv w (sin θ ^ 2) := by
    have h := deriv.scomp θ ((hw.differentiableOn.analyticAt hU).differentiableAt)
      (hφ θ).differentiableAt
    rw [(hφ θ).deriv, smul_eq_mul] at h
    exact h
  -- Write the denominators `z - 1` and `z - a` through `cos² θ` and `a - z`; the terms with the
  -- denominator `a - z` are then multiples of the atom `(a - z)⁻¹`, so no case split on
  -- `z = a` is needed.
  have e1 : sin θ ^ 2 - 1 = -cos θ ^ 2 := by linear_combination sin_sq_add_cos_sq θ
  have e2 : sin θ ^ 2 - a = -(a - sin θ ^ 2) := by ring
  simp only [W, h1, h2, e1, e2, sin_two_mul, div_eq_mul_inv, mul_inv, inv_neg]
  field_simp
  ring

/-- **The Jacobi form of Heun's equation** (DLMF 31.2.7–31.2.8; Ronveaux Part A, §2.4). Let
`k ≠ 0` be a real modulus with `k² < 1` and `a = k⁻²`. If `w` solves Heun's equation on a
neighborhood of `sn²(ζ, k)`, with `sn(ζ, k) ≠ 0` and `cn(ζ, k) ≠ 0` (for instance for
`ζ ∈ (0, K(k))`), then `W(ζ) = w(sn²(ζ, k))` satisfies
`W'' + ((2γ - 1) cn dn/sn - (2δ - 1) sn dn/cn - (2ε - 1) k² sn cn/dn) W'`
`+ 4k²(αβ sn² - q) W = 0` at `ζ`, where `ε = α + β + 1 - γ - δ`. -/
public theorem heun_jacobi_form {k : ℝ} (hk : k ^ 2 < 1) (hk₀ : k ≠ 0) {ζ : ℝ}
    (hU : U ∈ 𝓝 ((jacobiSn k ζ : ℂ) ^ 2))
    (hw : IsHeunSolutionOn ((k : ℂ) ^ 2)⁻¹ q α β γ δ w U)
    (hs : jacobiSn k ζ ≠ 0) (hc : jacobiCn k ζ ≠ 0) :
    let W := fun ζ : ℝ ↦ w ((jacobiSn k ζ : ℂ) ^ 2)
    deriv (deriv W) ζ
      + ((2 * γ - 1) * (jacobiCn k ζ * jacobiDn k ζ / jacobiSn k ζ)
        - (2 * δ - 1) * (jacobiSn k ζ * jacobiDn k ζ / jacobiCn k ζ)
        - (2 * heunEps α β γ δ - 1) * k ^ 2 * (jacobiSn k ζ * jacobiCn k ζ / jacobiDn k ζ))
          * deriv W ζ
      + 4 * k ^ 2 * (α * β * jacobiSn k ζ ^ 2 - q) * W ζ = 0 := by
  intro W
  set φ : ℝ → ℂ := fun v ↦ (jacobiSn k v : ℂ) ^ 2 with hφdef
  have hφ (v : ℝ) : HasDerivAt φ (2 * jacobiSn k v * (jacobiCn k v * jacobiDn k v) : ℝ) v := by
    simpa only [hφdef, Complex.ofReal_pow] using (Real.hasDerivAt_jacobiSn_sq hk v).ofReal_comp
  have hφ' : deriv φ = fun v ↦ ((2 * jacobiSn k v * (jacobiCn k v * jacobiDn k v) : ℝ) : ℂ) :=
    funext fun v ↦ (hφ v).deriv
  have hφ'' : HasDerivAt (deriv φ) (2 * (1 - 2 * (1 + k ^ 2) * jacobiSn k ζ ^ 2
      + 3 * k ^ 2 * (jacobiSn k ζ ^ 2) ^ 2) : ℝ) ζ := by
    have h := (Real.hasDerivAt_deriv_jacobiSn_sq hk ζ).ofReal_comp
    rwa [funext fun v ↦ (Real.hasDerivAt_jacobiSn_sq hk v).deriv, ← hφ'] at h
  have h2 := hw.deriv_deriv_comp (φ := φ) hU (.of_forall fun v ↦ (hφ v).differentiableAt)
    hφ''.differentiableAt
  rw [hφ''.deriv, (hφ ζ).deriv] at h2
  have h1 : deriv W ζ = (2 * jacobiSn k ζ * (jacobiCn k ζ * jacobiDn k ζ) : ℝ) *
      deriv w (φ ζ) := by
    have h := deriv.scomp ζ ((hw.differentiableOn.analyticAt hU).differentiableAt)
      (hφ ζ).differentiableAt
    rw [(hφ ζ).deriv, smul_eq_mul] at h
    exact h
  have hd : (jacobiDn k ζ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.jacobiDn_pos hk ζ).ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk₀
  have e1 : (jacobiSn k ζ : ℂ) ^ 2 - 1 = -(jacobiCn k ζ : ℂ) ^ 2 := by
    exact_mod_cast by linear_combination Real.jacobiSn_sq_add_jacobiCn_sq k ζ
  have hd2 : (jacobiDn k ζ : ℂ) ^ 2 = 1 - (k : ℂ) ^ 2 * (jacobiSn k ζ : ℂ) ^ 2 := by
    exact_mod_cast Real.jacobiDn_sq hk.le ζ
  have e2 : (jacobiSn k ζ : ℂ) ^ 2 - ((k : ℂ) ^ 2)⁻¹ = -(jacobiDn k ζ : ℂ) ^ 2 / (k : ℂ) ^ 2 := by
    rw [hd2]
    field_simp
    ring
  have hcs : (jacobiSn k ζ : ℂ) ^ 2 + (jacobiCn k ζ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.jacobiSn_sq_add_jacobiCn_sq k ζ
  simp only [W, h1, h2, φ, e1, e2]
  push_cast
  field_simp
  linear_combination 2 * deriv w ((jacobiSn k ζ : ℂ) ^ 2) *
    (((k : ℂ) ^ 2 * (jacobiSn k ζ : ℂ) ^ 2 - (jacobiDn k ζ : ℂ) ^ 2) * hcs
      + (2 * (jacobiSn k ζ : ℂ) ^ 2 - 1) * hd2)

end TauCeti
