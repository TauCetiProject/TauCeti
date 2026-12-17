/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Product identities for the Dedekind eta function

Mathlib's Dedekind eta function is `η(τ) = q^{1/24} ∏_{n ≥ 1} (1 - qⁿ)` with `q = e^{2π i τ}` and
`q^{1/24} = e^{2π i τ / 24}` (`ModularForm.eta`). This file compares `η` at `2τ`, `τ / 2` and
`(τ + 1) / 2` with `η(τ)` by explicit products: with `s = e^{π i τ}`, so that `q = s²`,
* `η(2τ) = e^{π i τ / 12} η(τ) ∏_{n ≥ 1} (1 + qⁿ)`;
* `η(τ / 2) = e^{-π i τ / 24} η(τ) ∏_{n ≥ 0} (1 - s^{2n+1})`;
* `η((τ + 1) / 2) = e^{π i / 24} e^{-π i τ / 24} η(τ) ∏_{n ≥ 0} (1 + s^{2n+1})`.

Up to powers of `q`, the three products on the right are Weber's modular functions `𝔣₂/√2`, `𝔣₁`
and `𝔣`, so these identities express Weber's functions, and the level-two Siegel functions, as
quotients of eta values. The file also records the square of the
transformation of `η` under `S : τ ↦ -1/τ`, `η(-1/τ)² = -i τ η(τ)²`, which avoids the branch of
`√τ` in Mathlib's `ModularForm.eta_comp_eq_csqrt_I_inv`, and compares that transformation at `τ`
and at `c τ` for real `c > 0`, where the branches of `√(c τ)` and `√τ` differ by the factor `√c`.

The discriminant product is also bundled as `Δ(τ) = q·u(q)`, where `u` is analytic on the
open unit disc and normalized by `u(0) = 1`. This form is convenient for cusp-germ arguments.

## Main results

* `TauCeti.ModularForm.eta_eq_exp_mul_tprod`: `η(τ) = e^{2π i τ / 24} ∏_{n ≥ 1} (1 - qⁿ)`.
* `TauCeti.ModularForm.norm_eta_q_lt_one`: the factors `qⁿ` of the product have modulus less
  than one.
* `TauCeti.ModularForm.discriminant_eq_qParam_mul_tprod_pow`: `Δ(τ) = q (∏_{n ≥ 1} (1 - qⁿ))²⁴`,
  the product form of the discriminant with the power taken outside the product.
* `TauCeti.ModularForm.discriminantCuspUnit`: the normalized product unit `u(q)`.
* `TauCeti.ModularForm.discriminant_eq_qParam_mul_unit`: the factorization `Δ(τ) = q·u(q)`.
* `TauCeti.ModularForm.tendsto_eta_div_exp`: `η(z) / e^{2π i z / 24} → 1` as `Im z → ∞`.
* `TauCeti.ModularForm.mdifferentiable_eta_zpow`: the integer powers of `η` are holomorphic on
  the upper half-plane.
* `TauCeti.ModularForm.isBigO_eta_zpow_atImInfty`: `η(τ) ^ m = O(exp (-π m Im τ / 12))` at `i∞`
  for every integer `m`.
* `TauCeti.ModularForm.eta_two_mul`, `TauCeti.ModularForm.eta_div_two`,
  `TauCeti.ModularForm.eta_add_one_div_two`: the three product identities above.
* `TauCeti.ModularForm.eta_neg_one_div_sq`: `η(-1/τ)² = -i τ η(τ)²` on the upper half-plane.
* `TauCeti.ModularForm.eta_neg_one_div_ofReal_mul_mul`: `η(-1/(c τ)) η(τ) = √c η(c τ) η(-1/τ)`
  for real `c > 0`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §12 (Weber's functions as eta quotients).
-/

public section

open Complex Filter Topology
open scoped Real ModularForm Manifold

namespace TauCeti.ModularForm

/-- Mathlib's Dedekind eta function as an exponential times the Euler product:
`η(τ) = e^{2π i τ / 24} ∏_{n ≥ 1} (1 - qⁿ)` with `q = e^{2π i τ}`. -/
theorem eta_eq_exp_mul_tprod (τ : ℂ) :
    η τ = cexp (2 * π * I * τ / 24) * ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  simp only [_root_.ModularForm.eta, _root_.ModularForm.eta_q_eq_pow, Function.Periodic.qParam,
    ofReal_ofNat]

/-- On the upper half-plane, the powers `eta_q n τ = q^(n+1)` of `q = e^{2π i τ}` have modulus
less than one. -/
theorem norm_eta_q_lt_one (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖_root_.ModularForm.eta_q n τ‖ < 1 := by
  simpa using pow_lt_one₀ (norm_nonneg _) (Function.Periodic.norm_qParam_lt_one one_pos hτ)
    n.succ_ne_zero

/-- The discriminant as `q = e^{2π i τ}` times the twenty-fourth power of the Euler product:
`Δ(τ) = q (∏_{n ≥ 1} (1 - qⁿ))²⁴`. Mathlib's `ModularForm.discriminant_eq_q_prod` states this with
the power inside the product. -/
theorem discriminant_eq_qParam_mul_tprod_pow (τ : UpperHalfPlane) :
    _root_.ModularForm.discriminant τ =
      Function.Periodic.qParam 1 (τ : ℂ) * (∏' n, (1 - _root_.ModularForm.eta_q n τ)) ^ 24 := by
  rw [_root_.ModularForm.discriminant_eq_q_prod]
  congr 1
  exact (_root_.ModularForm.multipliableLocallyUniformlyOn_eta.multipliable
    τ.coe_im_pos).tprod_pow _

/-- `η(z) ~ e^{2 π i z / 24}` as `Im z → ∞`: the quotient `η(z) / e^{2 π i z / 24}` is the Euler
product `∏_{n ≥ 1} (1 - qⁿ)`, which tends to `1` as `q = e^{2 π i z} → 0`. -/
theorem tendsto_eta_div_exp :
    Tendsto (fun z : ℂ ↦ η z / cexp (2 * π * I * z / 24)) (comap im atTop) (𝓝 1) := by
  have hq : Tendsto (fun z : ℂ ↦ cexp (2 * π * I * z)) (comap im atTop) (𝓝 0) :=
    ((Function.Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds).congr
      fun z ↦ by simp [Function.Periodic.qParam]
  refine (tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ 1) hq (by simpa using hq)).congr
    fun z ↦ ?_
  simp only [mul_one]
  rw [eta_eq_exp_mul_tprod, mul_div_cancel_left₀ _ (exp_ne_zero _)]

/-- The integer powers of `η` are holomorphic on the upper half-plane, where `η` has no zeros. -/
theorem mdifferentiable_eta_zpow (m : ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ : UpperHalfPlane ↦ η τ ^ m := fun τ ↦
  ((_root_.ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.im_pos).zpow
    (Or.inl (_root_.ModularForm.eta_ne_zero τ.im_pos))).mdifferentiableAt.comp τ
    τ.mdifferentiable_coe

/-- **Growth of the powers of `η` at `i∞`.** For every integer `m`,
`η(τ) ^ m = O(exp (-π m Im τ / 12))` as `Im τ → ∞`: `η(τ)` is asymptotic to `e^{2π i τ / 24}`,
whose modulus is `exp (-π Im τ / 12)`. For negative `m` this bounds the growth of `η ^ (-m)⁻¹`,
since `η` has no zeros on the upper half-plane. -/
theorem isBigO_eta_zpow_atImInfty (m : ℤ) :
    (fun τ : UpperHalfPlane ↦ η τ ^ m) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (-(π * m / 12) * τ.im) := by
  have h₁ : Tendsto (fun τ : UpperHalfPlane ↦ (η τ / cexp (2 * π * I * τ / 24)) ^ m)
      UpperHalfPlane.atImInfty (𝓝 1) := by
    simpa using (tendsto_eta_div_exp.comp UpperHalfPlane.tendsto_coe_atImInfty).zpow₀ m
      (Or.inl one_ne_zero)
  have h₂ : (fun τ : UpperHalfPlane ↦ cexp (2 * π * I * τ / 24) ^ m) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (-(π * m / 12) * τ.im) := by
    refine Asymptotics.isBigO_of_le _ fun τ ↦ le_of_eq ?_
    rw [← Complex.exp_intCast_mul, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 1
    simp only [mul_re, mul_im, div_re, div_im, ofReal_re, ofReal_im, I_re, I_im, intCast_re,
      intCast_im, re_ofNat, im_ofNat, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Complex.normSq_ofNat]
    ring
  refine ((h₁.isBigO_one ℝ).mul h₂).congr (fun τ ↦ ?_) fun τ ↦ one_mul _
  rw [div_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ (Complex.exp_ne_zero _))]

/-- `η(2τ) = e^{π i τ / 12} η(τ) ∏_{n ≥ 1} (1 + qⁿ)` on the upper half-plane, where
`q = e^{2π i τ}`. -/
theorem eta_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    η (2 * τ) = cexp (π * I * τ / 12) * η τ *
      ∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1)) := by
  have hq : cexp (2 * π * I * (2 * τ)) = cexp (2 * π * I * τ) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have he :
      cexp (2 * π * I * (2 * τ) / 24) = cexp (π * I * τ / 12) * cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod, hq, he,
    ← tprod_one_add_pow_mul_tprod_one_sub_pow (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)]
  ring

/-- `η(τ / 2) = e^{-π i τ / 24} η(τ) ∏_{n ≥ 0} (1 - s^{2n+1})` on the upper half-plane, where
`s = e^{π i τ}`. -/
theorem eta_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    η (τ / 2) = cexp (-(π * I * τ / 24)) * η τ *
      ∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 1)) := by
  have hs : cexp (2 * π * I * (τ / 2)) = cexp (π * I * τ) := by
    congr 1
    ring
  have he : cexp (2 * π * I * (τ / 2) / 24) =
      cexp (-(π * I * τ / 24)) * cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod, hs, he,
    tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul
      (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ),
    ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]
  ring

/-- `η((τ + 1) / 2) = e^{π i / 24} e^{-π i τ / 24} η(τ) ∏_{n ≥ 0} (1 + s^{2n+1})` on the upper
half-plane, where `s = e^{π i τ}`. -/
theorem eta_add_one_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    η ((τ + 1) / 2) = cexp (π * I / 24) * cexp (-(π * I * τ / 24)) * η τ *
      ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1)) := by
  have hs : cexp (2 * π * I * ((τ + 1) / 2)) = -cexp (π * I * τ) := by
    have harg : 2 * π * I * ((τ + 1) / 2) = π * I * τ + π * I := by ring
    rw [harg, Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  have he : cexp (2 * π * I * ((τ + 1) / 2) / 24) =
      cexp (π * I / 24) * cexp (-(π * I * τ / 24)) * cexp (2 * π * I * τ / 24) := by
    simp only [← Complex.exp_add]
    congr 1
    ring
  have hs' : ‖-cexp (π * I * τ)‖ < 1 := by
    rw [norm_neg]
    exact TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ
  rw [eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod, hs, he,
    tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hs', neg_sq,
    ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]
  simp only [sub_neg_pow_odd]
  ring

/-- **The square of the `S`-transformation of `η`**: `η(-1/τ)² = -i τ η(τ)²` on the upper
half-plane. -/
theorem eta_neg_one_div_sq {τ : ℂ} (hτ : 0 < τ.im) : η (-1 / τ) ^ 2 = -I * τ * η τ ^ 2 := by
  have h : η (-1 / τ) = (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * η τ) := by
    simpa using _root_.ModularForm.eta_comp_eq_csqrt_I_inv hτ
  rw [h, mul_pow, mul_pow, inv_pow, Complex.sq_sqrt, Complex.sq_sqrt, inv_I]
  ring

/-- **The `S`-transformation of `η` at a positive real multiple**: for real `c > 0`,
`η(-1/(c τ)) η(τ) = √c η(c τ) η(-1/τ)` on the upper half-plane. The branch of `√(c τ)` in
Mathlib's `ModularForm.eta_comp_eq_csqrt_I_inv` is `√c √τ`, so no sign is lost. -/
theorem eta_neg_one_div_ofReal_mul_mul {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    η (-1 / (c * τ)) * η τ = √c * η (c * τ) * η (-1 / τ) := by
  have hcτ : 0 < (c * τ : ℂ).im := by simpa [im_ofReal_mul] using mul_pos hc hτ
  have h₁ : η (-1 / (c * τ)) = (Complex.sqrt I)⁻¹ * (Complex.sqrt (c * τ) * η (c * τ)) := by
    simpa using _root_.ModularForm.eta_comp_eq_csqrt_I_inv hcτ
  have h₂ : η (-1 / τ) = (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * η τ) := by
    simpa using _root_.ModularForm.eta_comp_eq_csqrt_I_inv hτ
  have hsqrt : Complex.sqrt (c * τ) = √c * Complex.sqrt τ := by
    rw [Complex.sqrt_ofReal_mul hc.le τ, Complex.sqrt_of_nonneg (zero_le_real.2 hc.le), ofReal_re]
  rw [h₁, h₂, hsqrt]
  ring

/-- The normalized unit in the product expansion `Δ(τ) = q·u(q)`. -/
noncomputable def discriminantCuspUnit (q : ℂ) : ℂ :=
  ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24

theorem discriminantCuspUnit_def (q : ℂ) :
    discriminantCuspUnit q = ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24 := by rfl

/-- On the unit disc the discriminant cusp function is `q` times its normalized unit. -/
theorem discriminant_cuspFunction_eq_q_mul_unit :
    Set.EqOn (UpperHalfPlane.cuspFunction 1 _root_.ModularForm.discriminant)
      (fun q => q * discriminantCuspUnit q) (Metric.ball 0 1) := by
  simpa only [discriminantCuspUnit] using _root_.ModularForm.discriminant_cuspFunction_eqOn

/-- The discriminant product unit is holomorphic on the open unit disc. -/
theorem discriminantCuspUnit_differentiableOn :
    DifferentiableOn ℂ discriminantCuspUnit (Metric.ball 0 1) := by
  intro q hq
  exact _root_.ModularForm.differentiableOn_tprod_one_sub_pow_pow 24 q hq

@[simp] theorem discriminantCuspUnit_zero : discriminantCuspUnit 0 = 1 := by
  simp [discriminantCuspUnit]

/-- The discriminant cusp unit is differentiable at the origin. -/
theorem discriminantCuspUnit_differentiableAt_zero :
    DifferentiableAt ℂ discriminantCuspUnit 0 :=
  (discriminantCuspUnit_differentiableOn 0 (Metric.mem_ball_self one_pos)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-- The discriminant cusp unit is analytic at the origin. -/
theorem discriminantCuspUnit_analyticAt_zero :
    AnalyticAt ℂ discriminantCuspUnit 0 :=
  DifferentiableOn.analyticAt discriminantCuspUnit_differentiableOn
    (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)

/-- The native product formula identifies the discriminant with `q` times its cusp unit. -/
theorem discriminant_eq_qParam_mul_unit (τ : UpperHalfPlane) :
    _root_.ModularForm.discriminant τ = Function.Periodic.qParam 1 τ *
      discriminantCuspUnit (Function.Periodic.qParam 1 τ) := by
  simpa [discriminantCuspUnit, _root_.ModularForm.eta_q] using
    _root_.ModularForm.discriminant_eq_q_prod τ

end TauCeti.ModularForm
