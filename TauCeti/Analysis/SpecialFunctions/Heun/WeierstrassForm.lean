/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
import TauCeti.Analysis.ODE.SecondOrder.NormalForm
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import TauCeti.Analysis.SpecialFunctions.Heun.TrigonometricForm

/-!
# The Weierstrass form of Heun's equation

Let `e₁, e₂, e₃` be the values of `℘` at the three points `u₁, u₂, u₃` of order two of a period
lattice, and let `a = (e₁ - e₃)/(e₂ - e₃)`. The substitution `z = (℘(ξ) - e₃)/(e₂ - e₃)`, with the
prefactor `(℘(ξ) - e₃)^{(1-2γ)/4} (℘(ξ) - e₂)^{(1-2δ)/4} (℘(ξ) - e₁)^{(1-2ε)/4}`, turns Heun's
equation into an equation without first-derivative term whose coefficient is a linear combination
of `℘(ξ)` and its three translates by the points of order two (DLMF 31.2.9–31.2.12).

## Main results

* `TauCeti.heun_weierstrass_form`: the Weierstrass form of Heun's equation, DLMF 31.2.11, with the
  constants 31.2.12.

## References

* *NIST Digital Library of Mathematical Functions*, equations 31.2.9–31.2.12.

The statement is `DLMF.Heun.heun_weierstrassForm` in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Heun/DoublyPeriodic.lean`, restated at a
point and for a `PeriodPair`; the proof follows the one there.
-/

public section

open Complex Filter PeriodPair
open scoped Topology

namespace TauCeti

/-- The coefficient of `w'` vanishes in the Weierstrass form of Heun's equation: with `x = ℘(ξ)`,
`y = ℘'(ξ)`, `y₂ = ℘''(ξ)` and `d = e₂ - e₃`. -/
private theorem weierstrass_form_coeff_one {x y y₂ e₁ e₂ e₃ γ δ ε : ℂ} (h₁ : x - e₁ ≠ 0)
    (h₂ : x - e₂ ≠ 0) (h₃ : x - e₃ ≠ 0) (hd : e₂ - e₃ ≠ 0)
    (hy : y ^ 2 = 4 * (x - e₁) * (x - e₂) * (x - e₃))
    (hy₂ : y₂ = 2 * ((x - e₁) * (x - e₂) + (x - e₁) * (x - e₃) + (x - e₂) * (x - e₃))) :
    y₂ / (e₂ - e₃) - (y / (e₂ - e₃)) ^ 2 * (γ / ((x - e₃) / (e₂ - e₃)) +
        δ / ((x - e₂) / (e₂ - e₃)) + ε / ((x - e₁) / (e₂ - e₃))) +
      2 * (y * ((2 * γ - 1) / 4 / (x - e₃) + (2 * δ - 1) / 4 / (x - e₂) +
        (2 * ε - 1) / 4 / (x - e₁))) * (y / (e₂ - e₃)) = 0 := by
  rw [hy₂, div_pow, hy, show ∀ s : ℂ, 2 * (y * s) * (y / (e₂ - e₃)) = 2 * s * y ^ 2 / (e₂ - e₃) from
    fun s ↦ by ring, hy]
  field_simp
  ring

/-- The coefficient of `w` in the Weierstrass form of Heun's equation: with `x = ℘(ξ)`,
`y = ℘'(ξ)`, `y₂ = ℘''(ξ)` and `p_j = ℘(ξ + u_j)`. -/
private theorem weierstrass_form_coeff_zero {x y y₂ e₁ e₂ e₃ p₁ p₂ p₃ q α β γ δ ε : ℂ}
    (hε : γ + δ + ε = α + β + 1) (h₁ : x - e₁ ≠ 0) (h₂ : x - e₂ ≠ 0) (h₃ : x - e₃ ≠ 0)
    (hd : e₂ - e₃ ≠ 0)
    (hy : y ^ 2 = 4 * (x - e₁) * (x - e₂) * (x - e₃))
    (hy₂ : y₂ = 2 * ((x - e₁) * (x - e₂) + (x - e₁) * (x - e₃) + (x - e₂) * (x - e₃)))
    (hp₁ : (p₁ - e₁) * (x - e₁) = (e₁ - e₂) * (e₁ - e₃))
    (hp₂ : (p₂ - e₂) * (x - e₂) = (e₂ - e₁) * (e₂ - e₃))
    (hp₃ : (p₃ - e₃) * (x - e₃) = (e₃ - e₁) * (e₃ - e₂)) :
    (y * ((2 * γ - 1) / 4 / (x - e₃) + (2 * δ - 1) / 4 / (x - e₂) +
        (2 * ε - 1) / 4 / (x - e₁))) ^ 2 +
      (y₂ * ((2 * γ - 1) / 4 / (x - e₃) + (2 * δ - 1) / 4 / (x - e₂) +
          (2 * ε - 1) / 4 / (x - e₁)) -
        y ^ 2 * ((2 * γ - 1) / 4 / (x - e₃) ^ 2 + (2 * δ - 1) / 4 / (x - e₂) ^ 2 +
          (2 * ε - 1) / 4 / (x - e₁) ^ 2)) -
      (y / (e₂ - e₃)) ^ 2 * ((α * β * ((x - e₃) / (e₂ - e₃)) - q) /
        ((x - e₃) / (e₂ - e₃) * ((x - e₂) / (e₂ - e₃)) * ((x - e₁) / (e₂ - e₃)))) +
      (e₁ * (γ + δ - 1) ^ 2 + e₂ * (γ + ε - 1) ^ 2 + e₃ * (δ + ε - 1) ^ 2
          - 4 * α * β * e₃ - 4 * q * (e₂ - e₃)
        + (4 * α * β - (γ + δ + ε - 1 / 2) * (γ + δ + ε - 3 / 2)) * x
        - (ε - 1 / 2) * (ε - 3 / 2) * p₁ - (δ - 1 / 2) * (δ - 3 / 2) * p₂
        - (γ - 1 / 2) * (γ - 3 / 2) * p₃) = 0 := by
  obtain rfl : α = γ + δ + ε - β - 1 := by linear_combination -hε
  rw [← eq_div_iff h₁, sub_eq_iff_eq_add] at hp₁
  rw [← eq_div_iff h₂, sub_eq_iff_eq_add] at hp₂
  rw [← eq_div_iff h₃, sub_eq_iff_eq_add] at hp₃
  rw [mul_pow, div_pow, hy, hy₂, hp₁, hp₂, hp₃]
  field_simp
  ring

/-- The derivative of the prefactor of the Weierstrass form, for any function `f` in place of
`℘`. -/
private theorem hasDerivAt_mul_cpow_mul_cpow {f : ℂ → ℂ} {f' z c₁ c₂ c₃ s₁ s₂ s₃ : ℂ}
    (hf : HasDerivAt f f' z) (h₁ : f z - c₁ ∈ slitPlane) (h₂ : f z - c₂ ∈ slitPlane)
    (h₃ : f z - c₃ ∈ slitPlane) :
    HasDerivAt (fun z ↦ (f z - c₃) ^ s₃ * (f z - c₂) ^ s₂ * (f z - c₁) ^ s₁)
      (f' * (s₃ / (f z - c₃) + s₂ / (f z - c₂) + s₁ / (f z - c₁)) *
        ((f z - c₃) ^ s₃ * (f z - c₂) ^ s₂ * (f z - c₁) ^ s₁)) z := by
  have hpow {c s : ℂ} (h : f z - c ∈ slitPlane) :
      HasDerivAt (fun z ↦ (f z - c) ^ s) (f' * (s / (f z - c)) * (f z - c) ^ s) z := by
    refine ((hf.sub_const c).cpow_const h).congr_deriv ?_
    rw [cpow_sub _ _ (slitPlane_ne_zero h), cpow_one]
    ring
  exact (((hpow h₃).fun_mul (hpow h₂)).fun_mul (hpow h₁)).congr_deriv (by ring)

/-- The Weierstrass form of Heun's equation, for a function `f` with
`f'² = 4 (f - e₁) (f - e₂) (f - e₃)` and the corresponding second derivative at `ξ`. -/
private theorem weierstrass_form_aux {f f' : ℂ → ℂ} {f₂ ξ e₁ e₂ e₃ p₁ p₂ p₃ q α β γ δ : ℂ}
    {w : ℂ → ℂ} {U : Set ℂ} (hw : IsHeunSolutionOn ((e₁ - e₃) / (e₂ - e₃)) q α β γ δ w U)
    (hU : U ∈ 𝓝 ((f ξ - e₃) / (e₂ - e₃))) (hf : ∀ᶠ z in 𝓝 ξ, HasDerivAt f (f' z) z)
    (hf' : HasDerivAt f' f₂ ξ) (h₁ : f ξ - e₁ ∈ slitPlane) (h₂ : f ξ - e₂ ∈ slitPlane)
    (h₃ : f ξ - e₃ ∈ slitPlane) (hd : e₂ - e₃ ≠ 0)
    (hy : f' ξ ^ 2 = 4 * (f ξ - e₁) * (f ξ - e₂) * (f ξ - e₃))
    (hy₂ : f₂ = 2 * ((f ξ - e₁) * (f ξ - e₂) + (f ξ - e₁) * (f ξ - e₃) +
      (f ξ - e₂) * (f ξ - e₃)))
    (hp₁ : (p₁ - e₁) * (f ξ - e₁) = (e₁ - e₂) * (e₁ - e₃))
    (hp₂ : (p₂ - e₂) * (f ξ - e₂) = (e₂ - e₁) * (e₂ - e₃))
    (hp₃ : (p₃ - e₃) * (f ξ - e₃) = (e₃ - e₁) * (e₃ - e₂)) :
    let ε := heunEps α β γ δ
    let W := fun ξ ↦ (f ξ - e₃) ^ ((2 * γ - 1) / 4) * (f ξ - e₂) ^ ((2 * δ - 1) / 4) *
      (f ξ - e₁) ^ ((2 * ε - 1) / 4) * w ((f ξ - e₃) / (e₂ - e₃))
    deriv (deriv W) ξ + (e₁ * (γ + δ - 1) ^ 2 + e₂ * (γ + ε - 1) ^ 2 + e₃ * (δ + ε - 1) ^ 2
        - 4 * α * β * e₃ - 4 * q * (e₂ - e₃)
      + (4 * α * β - (γ + δ + ε - 1 / 2) * (γ + δ + ε - 3 / 2)) * f ξ
      - (ε - 1 / 2) * (ε - 3 / 2) * p₁ - (δ - 1 / 2) * (δ - 3 / 2) * p₂
      - (γ - 1 / 2) * (γ - 3 / 2) * p₃) * W ξ = 0 := by
  intro ε W
  have n₁ := slitPlane_ne_zero h₁
  have n₂ := slitPlane_ne_zero h₂
  have n₃ := slitPlane_ne_zero h₃
  have hfξ := hf.self_of_nhds
  -- the prefactor and the derivative of its logarithmic derivative
  have hslit {c : ℂ} (h : f ξ - c ∈ slitPlane) : ∀ᶠ z in 𝓝 ξ, f z - c ∈ slitPlane :=
    (hfξ.continuousAt.sub_const c).eventually_mem (isOpen_slitPlane.mem_nhds h)
  have hφ := (((hf.and (hslit h₁)).and (hslit h₂)).and (hslit h₃)).mono fun z hz ↦
    hasDerivAt_mul_cpow_mul_cpow (s₁ := (2 * ε - 1) / 4) (s₂ := (2 * δ - 1) / 4)
      (s₃ := (2 * γ - 1) / 4) hz.1.1.1 hz.1.1.2 hz.1.2 hz.2
  have hinv {c s : ℂ} (h : f ξ - c ≠ 0) :
      HasDerivAt (fun z ↦ s / (f z - c)) (-(f' ξ * (s / (f ξ - c) ^ 2))) ξ :=
    ((hasDerivAt_const ξ s).fun_div (hfξ.sub_const c) h).congr_deriv (by ring)
  have hL := hf'.fun_mul (((hinv (s := (2 * γ - 1) / 4) n₃).fun_add
    (hinv (s := (2 * δ - 1) / 4) n₂)).fun_add (hinv (s := (2 * ε - 1) / 4) n₁))
  -- the substitution and its first two derivatives
  have hz : ∀ᶠ z in 𝓝 ξ, HasDerivAt (fun z ↦ (f z - e₃) / (e₂ - e₃)) (f' z / (e₂ - e₃)) z :=
    hf.mono fun z hz ↦ (hz.sub_const e₃).div_const _
  have hz' := (hf'.div_const (e₂ - e₃)).congr_of_eventuallyEq (hz.mono fun z hz ↦ hz.deriv)
  have hwan := hw.differentiableOn.analyticAt hU
  have hv : AnalyticAt ℂ (fun z ↦ w ((f z - e₃) / (e₂ - e₃))) ξ :=
    hwan.fun_comp_of_eq (analyticAt_iff_eventually_differentiableAt.2
      (hz.mono fun z hz ↦ hz.differentiableAt)) rfl
  have hv₂ := hw.deriv_deriv_comp (φ := fun z ↦ (f z - e₃) / (e₂ - e₃)) hU
    (hz.mono fun z hz ↦ hz.differentiableAt) hz'.differentiableAt
  rw [hz'.deriv, hz.self_of_nhds.deriv,
    show (f ξ - e₃) / (e₂ - e₃) - 1 = (f ξ - e₂) / (e₂ - e₃) by field_simp; ring,
    div_sub_div_same, sub_sub_sub_cancel_right] at hv₂
  have hW := deriv_deriv_mul_of_hasDerivAt_mul hφ hL
    (hv.eventually_analyticAt.mono fun z hz ↦ hz.differentiableAt) hv.deriv.differentiableAt
  have hv₁ : HasDerivAt (fun z ↦ w ((f z - e₃) / (e₂ - e₃))) _ ξ :=
    hwan.differentiableAt.hasDerivAt.comp ξ hz.self_of_nhds
  rw [hv₁.deriv, hv₂] at hW
  simp only [W]
  rw [hW]
  linear_combination ((f ξ - e₃) ^ ((2 * γ - 1) / 4) * (f ξ - e₂) ^ ((2 * δ - 1) / 4) *
    (f ξ - e₁) ^ ((2 * ε - 1) / 4)) * (deriv w ((f ξ - e₃) / (e₂ - e₃)) *
      weierstrass_form_coeff_one (γ := γ) (δ := δ) (ε := ε) n₁ n₂ n₃ hd hy hy₂ +
    w ((f ξ - e₃) / (e₂ - e₃)) * weierstrass_form_coeff_zero (q := q)
      (add_add_heunEps α β γ δ) n₁ n₂ n₃ hd hy hy₂ hp₁ hp₂ hp₃)

/-- **The Weierstrass form of Heun's equation** (DLMF 31.2.9–31.2.12). Let `u₁, u₂, u₃` represent
the three classes of order two modulo the lattice of `L`, let `e_j = ℘(u_j)`, and let `w` solve
Heun's equation with `a = (e₁ - e₃)/(e₂ - e₃)` on a neighborhood of `(℘(ξ) - e₃)/(e₂ - e₃)`. If `ξ`
is not a lattice point and the three `℘(ξ) - e_j` lie in the slit plane, then the function `W` with
`w((℘ - e₃)/(e₂ - e₃)) = (℘ - e₃)^{(1-2γ)/4} (℘ - e₂)^{(1-2δ)/4} (℘ - e₁)^{(1-2ε)/4} W`
(principal powers) satisfies at `ξ`
`W'' + (H + b₀ ℘(ξ) + b₁ ℘(ξ + u₁) + b₂ ℘(ξ + u₂) + b₃ ℘(ξ + u₃)) W = 0`, where
`b₀ = 4αβ - (γ + δ + ε - 1/2)(γ + δ + ε - 3/2)`, `b₁ = -(ε - 1/2)(ε - 3/2)`,
`b₂ = -(δ - 1/2)(δ - 3/2)`, `b₃ = -(γ - 1/2)(γ - 3/2)`,
`H = e₁(γ + δ - 1)² + e₂(γ + ε - 1)² + e₃(δ + ε - 1)² - 4αβe₃ - 4q(e₂ - e₃)`
and `ε = α + β + 1 - γ - δ`. -/
theorem heun_weierstrass_form {L : PeriodPair} {u₁ u₂ u₃ : ℂ} (hu₁ : u₁ ∉ L.lattice)
    (hu₂ : u₂ ∉ L.lattice) (hu₃ : u₃ ∉ L.lattice) (h2u₁ : 2 * u₁ ∈ L.lattice)
    (h2u₂ : 2 * u₂ ∈ L.lattice) (h2u₃ : 2 * u₃ ∈ L.lattice) (h₁₂ : u₁ - u₂ ∉ L.lattice)
    (h₁₃ : u₁ - u₃ ∉ L.lattice) (h₂₃ : u₂ - u₃ ∉ L.lattice) {a q α β γ δ : ℂ} {w : ℂ → ℂ}
    {U : Set ℂ} {ξ : ℂ} (ha : a = (℘[L] u₁ - ℘[L] u₃) / (℘[L] u₂ - ℘[L] u₃))
    (hw : IsHeunSolutionOn a q α β γ δ w U)
    (hU : U ∈ 𝓝 ((℘[L] ξ - ℘[L] u₃) / (℘[L] u₂ - ℘[L] u₃))) (hξ : ξ ∉ L.lattice)
    (h₁ : ℘[L] ξ - ℘[L] u₁ ∈ slitPlane) (h₂ : ℘[L] ξ - ℘[L] u₂ ∈ slitPlane)
    (h₃ : ℘[L] ξ - ℘[L] u₃ ∈ slitPlane) :
    let ε := heunEps α β γ δ
    let W := fun ξ ↦ (℘[L] ξ - ℘[L] u₃) ^ ((2 * γ - 1) / 4) *
      (℘[L] ξ - ℘[L] u₂) ^ ((2 * δ - 1) / 4) * (℘[L] ξ - ℘[L] u₁) ^ ((2 * ε - 1) / 4) *
        w ((℘[L] ξ - ℘[L] u₃) / (℘[L] u₂ - ℘[L] u₃))
    deriv (deriv W) ξ +
      (℘[L] u₁ * (γ + δ - 1) ^ 2 + ℘[L] u₂ * (γ + ε - 1) ^ 2 + ℘[L] u₃ * (δ + ε - 1) ^ 2
          - 4 * α * β * ℘[L] u₃ - 4 * q * (℘[L] u₂ - ℘[L] u₃)
        + (4 * α * β - (γ + δ + ε - 1 / 2) * (γ + δ + ε - 3 / 2)) * ℘[L] ξ
        - (ε - 1 / 2) * (ε - 3 / 2) * ℘[L] (ξ + u₁) - (δ - 1 / 2) * (δ - 3 / 2) * ℘[L] (ξ + u₂)
        - (γ - 1 / 2) * (γ - 3 / 2) * ℘[L] (ξ + u₃)) * W ξ = 0 := by
  subst ha
  have hadd {u : ℂ} (hu : u ∉ L.lattice) (h : ℘[L] ξ - ℘[L] u ∈ slitPlane) :
      ξ + u ∉ L.lattice := fun h' ↦ slitPlane_ne_zero h
    (sub_eq_zero.2 ((L.weierstrassP_eq_weierstrassP_iff hξ hu).2 (.inr h')))
  have h₂₁ : u₂ - u₁ ∉ L.lattice := fun h ↦ h₁₂ (by simpa using neg_mem h)
  have h₃₁ : u₃ - u₁ ∉ L.lattice := fun h ↦ h₁₃ (by simpa using neg_mem h)
  have h₃₂ : u₃ - u₂ ∉ L.lattice := fun h ↦ h₂₃ (by simpa using neg_mem h)
  refine weierstrass_form_aux hw hU ((L.isClosed_lattice.isOpen_compl.eventually_mem hξ).mono
    fun z hz ↦ L.hasDerivAt_weierstrassP hz) (L.hasDerivAt_derivWeierstrassP hξ) h₁ h₂ h₃
    (sub_ne_zero.2 (L.weierstrassP_ne_of_sub_notMem hu₂ hu₃ h2u₃ h₂₃))
    (L.derivWeierstrassP_sq_eq_mul hu₁ hu₂ hu₃ h2u₁ h2u₂ h2u₃ h₁₂ h₁₃ h₂₃ hξ) ?_
    (L.weierstrassP_add_sub_mul_weierstrassP_sub_eq_mul hu₁ hu₂ hu₃ h2u₁ h2u₂ h2u₃ h₁₂ h₁₃ h₂₃ hξ
      (hadd hu₁ h₁))
    (L.weierstrassP_add_sub_mul_weierstrassP_sub_eq_mul hu₂ hu₁ hu₃ h2u₂ h2u₁ h2u₃ h₂₁ h₂₃ h₁₃ hξ
      (hadd hu₂ h₂))
    (L.weierstrassP_add_sub_mul_weierstrassP_sub_eq_mul hu₃ hu₁ hu₂ h2u₃ h2u₁ h2u₂ h₃₁ h₃₂ h₁₂ hξ
      (hadd hu₃ h₃))
  linear_combination -L.g₂_eq_four_mul_weierstrassP_sq_add hu₁ hu₂ h2u₁ h2u₂ h₁₂ / 2 +
    (4 * ℘[L] ξ - 2 * (℘[L] u₁ + ℘[L] u₂)) *
      L.weierstrassP_add_add_eq_zero hu₁ hu₂ hu₃ h2u₁ h2u₂ h2u₃ h₁₂ h₁₃ h₂₃

end TauCeti
