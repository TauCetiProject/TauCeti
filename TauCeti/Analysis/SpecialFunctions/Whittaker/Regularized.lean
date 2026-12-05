/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.M
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.LowerParameterPole
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The regularized Whittaker function `𝐌_{κ,μ}`

The regularized Whittaker function is

`𝐌_{κ,μ}(z) = e^{−z/2} z^{½+μ} 𝐌(½ + μ − κ, 1 + 2μ, z)`,

where `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` is Olver's regularized Kummer function
and `z^{½+μ}` is the principal power. Away from the poles `2μ ∈ {−1, −2, …}` of `Γ(1 + 2μ)` it
is Whittaker's `M_{κ,μ}(z)` (DLMF 13.14.2) divided by `Γ(1 + 2μ)`. At those poles `M_{κ,μ}` is the
totalized `0` and the quotient does not recover `𝐌_{κ,μ}`, which is the holomorphic extension of
the quotient in the parameters: unlike `M_{κ,μ}` it is entire in `κ` and `μ`. Its continuation
to the logarithmic plane `z = e^w` is
`Complex.regularizedWhittakerMLog κ μ w = e^{−e^w/2} e^{(½+μ)w} 𝐌(½ + μ − κ, 1 + 2μ, e^w)`, which
is entire in `(κ, μ, w)`.

## Main definitions

* `Complex.regularizedWhittakerM κ μ z`: the regularized Whittaker function `𝐌_{κ,μ}(z)`.
* `Complex.regularizedWhittakerMLog κ μ w`: `𝐌_{κ,μ}(e^w)` on the logarithmic plane.

## Main results

* `Complex.whittakerM_eq_Gamma_mul_regularizedWhittakerM`: `M_{κ,μ}(z) = Γ(1 + 2μ) 𝐌_{κ,μ}(z)`;
* `Complex.regularizedWhittakerM_ode`: Whittaker's equation (DLMF 13.14.1) for `𝐌_{κ,μ}`, for all
  `κ`, `μ`; `Complex.whittakerM_ode`: the equation for `M_{κ,μ}`;
* `Complex.hasDerivAt_regularizedWhittakerM`: the derivative on the slit plane;
* `Complex.differentiable_regularizedWhittakerMLog`: `(κ, μ, w) ↦ 𝐌_{κ,μ}(e^w)` is entire;
  `Complex.differentiable_regularizedWhittakerM_left`: `(κ, μ) ↦ 𝐌_{κ,μ}(z)` is entire;
  `Complex.differentiableAt_regularizedWhittakerM`: `𝐌_{κ,μ}` is holomorphic on the slit plane;
* `Complex.regularizedWhittakerM_zero_right`: `𝐌_{κ,μ}(0) = 0`;
* `Complex.regularizedWhittakerMLog_log`: on the principal sheet,
  `regularizedWhittakerMLog κ μ (log z) = 𝐌_{κ,μ}(z)`;
* `Complex.regularizedHGFun_singleton_eq_exp_mul_cpow_mul_regularizedWhittakerM`: the inverse
  relation DLMF 13.14.4, `𝐌(a, b, z) = e^{z/2} z^{−b/2} 𝐌_{b/2−a, b/2−½}(z)` for `z ≠ 0`;
* `Complex.hasSum_regularizedWhittakerM`: the power series DLMF 13.14.6;
* `Complex.regularizedWhittakerM_neg_natCast_add_one_div_two`: DLMF 13.14.7,
  `𝐌_{κ,−(n+1)/2}(z) = (−n/2 − κ)_{n+1} 𝐌_{κ,(n+1)/2}(z)`;
* `Complex.regularizedWhittakerMLog_add_pi_mul_I`, `Complex.regularizedWhittakerMLog_sub_pi_mul_I`,
  `Complex.regularizedWhittakerMLog_add_int_mul_two_pi_mul_I`: the continuation formulas
  DLMF 13.14.10 and 13.14.11.

## References

* NIST Digital Library of Mathematical Functions, §13.14, <https://dlmf.nist.gov/13.14>.

The definitions and the statements DLMF 13.14.4, 13.14.7, 13.14.10 and 13.14.11 follow the
lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Confluent/Basic/Whittaker.lean` (`regularizedWhittakerM`, `whittakerMOnLog`) and
`DLMF/Confluent/Whittaker.lean` (`kummerM_eq_whittakerM`, `tendsto_whittakerM_div_Gamma`,
`whittakerM_neg_argument`, `whittakerM_continuation`), here stated for the regularized function.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology Nat

namespace Complex

/-- The **regularized Whittaker function**
`𝐌_{κ,μ}(z) = e^{−z/2} z^{½+μ} 𝐌(½ + μ − κ, 1 + 2μ, z)`, with the principal power and Olver's
regularized Kummer function. Away from the poles of `Γ(1 + 2μ)` it is Whittaker's `M_{κ,μ}(z)`
(DLMF 13.14.2) divided by `Γ(1 + 2μ)`; it is entire in `κ` and `μ`, and so extends that quotient
holomorphically across the poles, where the totalized quotient does not recover it. -/
def regularizedWhittakerM (κ μ z : ℂ) : ℂ :=
  cexp (-z / 2) * z ^ (1 / 2 + μ) * regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} z

/-- The defining formula of `regularizedWhittakerM`. -/
theorem regularizedWhittakerM_def (κ μ z : ℂ) :
    regularizedWhittakerM κ μ z =
      cexp (-z / 2) * z ^ (1 / 2 + μ) * regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} z := (rfl)

/-- The regularized Whittaker function on the logarithmic plane,
`𝐌_{κ,μ}(e^w) = e^{−e^w/2} e^{(½+μ)w} 𝐌(½ + μ − κ, 1 + 2μ, e^w)`, in which the power `z^{½+μ}` is
continued along every path from the positive axis. -/
def regularizedWhittakerMLog (κ μ w : ℂ) : ℂ :=
  cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
    regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} (cexp w)

/-- The defining formula of `regularizedWhittakerMLog`. -/
theorem regularizedWhittakerMLog_def (κ μ w : ℂ) :
    regularizedWhittakerMLog κ μ w = cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
      regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} (cexp w) := (rfl)

/-- Whittaker's `M_{κ,μ}(z)` (DLMF 13.14.2) is `Γ(1 + 2μ) 𝐌_{κ,μ}(z)`, for all `κ`, `μ`, `z`. -/
theorem whittakerM_eq_Gamma_mul_regularizedWhittakerM (κ μ z : ℂ) :
    whittakerM κ μ z = Gamma (1 + 2 * μ) * regularizedWhittakerM κ μ z := by
  rw [whittakerM_def, regularizedWhittakerM_def, neg_div]
  ring

/-! ### Whittaker's equation -/

/-- The derivative of the regularized Whittaker function on the slit plane:
`𝐌_{κ,μ}'(z) = ((1/2 + μ) / z - 1/2) 𝐌_{κ,μ}(z)
  + e^{-z/2} z^{1/2 + μ} (1/2 + μ - κ) 𝐌(3/2 + μ - κ, 2 + 2μ, z)`. -/
theorem hasDerivAt_regularizedWhittakerM (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (regularizedWhittakerM κ μ)
      (((1 / 2 + μ) / z - 1 / 2) * regularizedWhittakerM κ μ z +
        exp (-(z / 2)) * z ^ (1 / 2 + μ) *
          ((1 / 2 + μ - κ) * regularizedHGFun {1 / 2 + μ - κ + 1} {1 + 2 * μ + 1} z)) z := by
  convert hasDerivAt_exp_mul_cpow_mul
    (hasDerivAt_regularizedHGFun_singleton (1 / 2 + μ - κ) (1 + 2 * μ) z) hz using 1
  · funext w
    rw [regularizedWhittakerM_def, neg_div]
  · rw [regularizedWhittakerM_def, neg_div]
    ring

/-- `𝐌_{κ,μ}` is complex differentiable on the slit plane. -/
theorem differentiableAt_regularizedWhittakerM (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (regularizedWhittakerM κ μ) z :=
  (hasDerivAt_regularizedWhittakerM κ μ hz).differentiableAt

/-- **Whittaker's equation** (DLMF 13.14.1) for the regularized function: on the slit plane,
`w = 𝐌_{κ,μ}` satisfies `w'' + (-1/4 + κ / z + (1/4 - μ²) / z²) w = 0`, for all complex `κ` and
`μ`. -/
theorem regularizedWhittakerM_ode (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (deriv (regularizedWhittakerM κ μ)) z +
      (-1 / 4 + κ / z + (1 / 4 - μ ^ 2) / z ^ 2) * regularizedWhittakerM κ μ z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  set F := regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} with hFdef
  have hF : Differentiable ℂ F := differentiable_regularizedHGFun_of_card_le (by simp)
  have hF' : Differentiable ℂ (deriv F) := by
    rw [hFdef, deriv_regularizedHGFun_singleton]
    exact (differentiable_regularizedHGFun_of_card_le (by simp)).const_mul _
  -- `𝐌_{κ,μ} = e^{-w/2} w^{1/2 + μ} H₀` and `𝐌_{κ,μ}' = e^{-w/2} w^{1/2 + μ} H₁`.
  have hD : deriv (regularizedWhittakerM κ μ) =ᶠ[𝓝 z] fun w =>
      exp (-(w / 2)) * w ^ (1 / 2 + μ) * (((1 / 2 + μ) / w - 1 / 2) * F w + deriv F w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    rw [(hasDerivAt_regularizedWhittakerM κ μ hw).deriv]
    simp only [hFdef, deriv_regularizedHGFun_singleton, regularizedWhittakerM_def, neg_div]
    ring
  have hH : HasDerivAt (fun w => ((1 / 2 + μ) / w - 1 / 2) * F w + deriv F w)
      (-((1 / 2 + μ) / z ^ 2) * F z + ((1 / 2 + μ) / z - 1 / 2) * deriv F z +
        deriv (deriv F) z) z := by
    have hinv : HasDerivAt (fun w : ℂ => (1 / 2 + μ) / w - 1 / 2) (-((1 / 2 + μ) / z ^ 2)) z := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hz0).const_mul (1 / 2 + μ)).sub_const (1 / 2)
    exact (hinv.mul (hF z).hasDerivAt).add (hF' z).hasDerivAt
  have h2 : deriv (deriv (regularizedWhittakerM κ μ)) z =
      exp (-(z / 2)) * z ^ (1 / 2 + μ) *
        (((1 / 2 + μ) / z - 1 / 2) * (((1 / 2 + μ) / z - 1 / 2) * F z + deriv F z) +
          (-((1 / 2 + μ) / z ^ 2) * F z + ((1 / 2 + μ) / z - 1 / 2) * deriv F z +
            deriv (deriv F) z)) := by
    rw [hD.deriv_eq]
    exact (hasDerivAt_exp_mul_cpow_mul hH hz).deriv
  -- Whittaker's equation for `𝐌_{κ,μ}` is `e^{-z/2} z^{1/2 + μ} / z` times Kummer's equation.
  have hK := regularizedHGFun_singleton_ode (1 / 2 + μ - κ) (1 + 2 * μ) z
  rw [Function.iterate_succ_apply', Function.iterate_one, ← hFdef] at hK
  rw [h2]
  simp only [regularizedWhittakerM_def, neg_div, ← hFdef]
  linear_combination (exp (-(z / 2)) * z ^ (1 / 2 + μ) * z⁻¹) * hK +
    exp (-(z / 2)) * z ^ (1 / 2 + μ) * (deriv F z - deriv (deriv F) z) * mul_inv_cancel₀ hz0

/-- **Whittaker's equation** (DLMF 13.14.1): on the slit plane, `w = M_{κ,μ}` satisfies
`w'' + (-1/4 + κ / z + (1/4 - μ²) / z²) w = 0`, for all complex `κ` and `μ`. -/
theorem whittakerM_ode (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (whittakerM κ μ) z +
      (-1 / 4 + κ / z + (1 / 4 - μ ^ 2) / z ^ 2) * whittakerM κ μ z = 0 := by
  have hM : whittakerM κ μ = fun w => Gamma (1 + 2 * μ) * regularizedWhittakerM κ μ w :=
    funext (whittakerM_eq_Gamma_mul_regularizedWhittakerM κ μ)
  rw [Function.iterate_succ_apply', Function.iterate_one, hM,
    deriv_const_mul_field', deriv_const_mul_field]
  linear_combination Gamma (1 + 2 * μ) * regularizedWhittakerM_ode κ μ hz

/-! ### The logarithmic plane and analyticity -/

/-- On the principal sheet, `regularizedWhittakerMLog κ μ (log z) = 𝐌_{κ,μ}(z)` for `z ≠ 0`. -/
theorem regularizedWhittakerMLog_log (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularizedWhittakerMLog κ μ (log z) = regularizedWhittakerM κ μ z := by
  rw [regularizedWhittakerMLog_def, exp_log hz, regularizedWhittakerM_def,
    cpow_def_of_ne_zero hz, mul_comm (log z)]

/-- `(κ, μ, w) ↦ 𝐌_{κ,μ}(e^w)` is entire (DLMF §13.14(ii)). -/
theorem differentiable_regularizedWhittakerMLog :
    Differentiable ℂ fun p : ℂ × ℂ × ℂ => regularizedWhittakerMLog p.1 p.2.1 p.2.2 := by
  have h : (fun p : ℂ × ℂ × ℂ => regularizedWhittakerMLog p.1 p.2.1 p.2.2) = fun p =>
      cexp (-cexp p.2.2 / 2) * cexp ((1 / 2 + p.2.1) * p.2.2) *
        regularizedHGFun {1 / 2 + p.2.1 - p.1} {1 + 2 * p.2.1} (cexp p.2.2) :=
    funext fun p => regularizedWhittakerMLog_def p.1 p.2.1 p.2.2
  rw [h]
  exact (by fun_prop : Differentiable ℂ fun p : ℂ × ℂ × ℂ =>
    cexp (-cexp p.2.2 / 2) * cexp ((1 / 2 + p.2.1) * p.2.2)).mul
    (Differentiable.regularizedHGFun_singleton
      (by fun_prop : Differentiable ℂ fun p : ℂ × ℂ × ℂ => 1 / 2 + p.2.1 - p.1)
      (by fun_prop) (by fun_prop))

/-- `𝐌_{κ,μ}(0) = 0` for all `κ`, `μ`: `0^{½+μ} = 0` for `μ ≠ −½`, and at `μ = −½` the Kummer
factor is `𝐌(a, 0, 0) = Γ(0)⁻¹ = 0`. -/
@[simp]
theorem regularizedWhittakerM_zero_right (κ μ : ℂ) : regularizedWhittakerM κ μ 0 = 0 := by
  rcases eq_or_ne (1 / 2 + μ) 0 with h | h
  · have hb : 1 + 2 * μ = 0 := by linear_combination 2 * h
    rw [regularizedWhittakerM_def, hb, regularizedHGFun_zero,
      regularizedHGFunCoeff_singleton_zero, Gamma_zero, inv_zero, mul_zero]
  · rw [regularizedWhittakerM_def, zero_cpow h, mul_zero, zero_mul]

/-- `(κ, μ) ↦ 𝐌_{κ,μ}(z)` is entire, for every `z`. -/
theorem differentiable_regularizedWhittakerM_left (z : ℂ) :
    Differentiable ℂ fun p : ℂ × ℂ => regularizedWhittakerM p.1 p.2 z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [regularizedWhittakerM_zero_right]
    exact differentiable_const 0
  have h : (fun p : ℂ × ℂ => regularizedWhittakerM p.1 p.2 z) =
      (fun p : ℂ × ℂ × ℂ => regularizedWhittakerMLog p.1 p.2.1 p.2.2) ∘
        fun p : ℂ × ℂ => (p.1, p.2, log z) :=
    funext fun p => (regularizedWhittakerMLog_log p.1 p.2 hz).symm
  rw [h]
  exact differentiable_regularizedWhittakerMLog.comp (by fun_prop)

/-! ### Kummer's function in Whittaker's form, and the power series -/

/-- **DLMF 13.14.4**, regularized: `𝐌(a, b, z) = e^{z/2} z^{−b/2} 𝐌_{b/2−a, b/2−½}(z)` for
`z ≠ 0` and all `a`, `b`. -/
theorem regularizedHGFun_singleton_eq_exp_mul_cpow_mul_regularizedWhittakerM (a b : ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    regularizedHGFun {a} {b} z =
      cexp (z / 2) * z ^ (-b / 2) * regularizedWhittakerM (b / 2 - a) (b / 2 - 1 / 2) z := by
  have hp : (1 / 2 + (b / 2 - 1 / 2) : ℂ) = b / 2 := by ring
  have ha : (1 / 2 + (b / 2 - 1 / 2) - (b / 2 - a) : ℂ) = a := by ring
  have hb : (1 + 2 * (b / 2 - 1 / 2) : ℂ) = b := by ring
  have hpow : z ^ (-b / 2) * z ^ (b / 2) = 1 := by
    rw [← cpow_add _ _ hz, neg_div, neg_add_cancel, cpow_zero]
  have hexp : cexp (z / 2) * cexp (-z / 2) = 1 := by
    rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  rw [regularizedWhittakerM_def, ha, hp, hb]
  linear_combination (-(regularizedHGFun {a} {b} z)) * (cexp (z / 2) * cexp (-z / 2) *
    hpow + hexp)

/-- **The power series DLMF 13.14.6**, regularized:
`𝐌_{κ,μ}(z) = e^{−z/2} z^{½+μ} ∑ₛ (½ + μ − κ)ₛ zˢ / (s! Γ(1 + 2μ + s))`, for all `κ`, `μ`, `z`. -/
theorem hasSum_regularizedWhittakerM (κ μ z : ℂ) :
    HasSum (fun s : ℕ => cexp (-z / 2) * z ^ (1 / 2 + μ) *
        ((ascPochhammer ℂ s).eval (1 / 2 + μ - κ) / (s ! * Gamma (1 + 2 * μ + s)) * z ^ s))
      (regularizedWhittakerM κ μ z) := by
  have h := (hasSum_regularizedHGFun (a := {1 / 2 + μ - κ}) (b := {1 + 2 * μ}) (by simp)
    z).mul_left (cexp (-z / 2) * z ^ (1 / 2 + μ))
  simp only [regularizedHGFunCoeff_singleton] at h
  rwa [regularizedWhittakerM_def]

/-- **DLMF 13.14.7**, regularized: at `2μ = −n − 1`,
`𝐌_{κ,−(n+1)/2}(z) = (−n/2 − κ)_{n+1} 𝐌_{κ,(n+1)/2}(z)`. Since `Γ(n + 2) = (n + 1)!`, this is
DLMF's `𝐌_{κ,−(n+1)/2}(z) = ((−n/2 − κ)_{n+1}/(n + 1)!) M_{κ,(n+1)/2}(z)`. -/
theorem regularizedWhittakerM_neg_natCast_add_one_div_two (κ z : ℂ) (n : ℕ) :
    regularizedWhittakerM κ (-((n : ℂ) + 1) / 2) z =
      (ascPochhammer ℂ (n + 1)).eval (-(n : ℂ) / 2 - κ) *
        regularizedWhittakerM κ (((n : ℂ) + 1) / 2) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hb : (1 + 2 * (-((n : ℂ) + 1) / 2)) = -(n : ℂ) := by ring
  have ha : (1 / 2 + -((n : ℂ) + 1) / 2 - κ) = -(n : ℂ) / 2 - κ := by ring
  have ha' : -(n : ℂ) / 2 - κ + n + 1 = 1 / 2 + ((n : ℂ) + 1) / 2 - κ := by ring
  have hb' : (n : ℂ) + 2 = 1 + 2 * (((n : ℂ) + 1) / 2) := by ring
  rw [regularizedWhittakerM_def, regularizedWhittakerM_def, hb, ha,
    regularizedHGFun_singleton_neg_natCast_right, ha', hb']
  have hpow : z ^ (1 / 2 + -((n : ℂ) + 1) / 2) * z ^ (n + 1) = z ^ (1 / 2 + ((n : ℂ) + 1) / 2) := by
    rw [← cpow_natCast, ← cpow_add _ _ hz]
    push_cast
    ring_nf
  linear_combination cexp (-z / 2) * (ascPochhammer ℂ (n + 1)).eval (-(n : ℂ) / 2 - κ) *
    regularizedHGFun {1 / 2 + ((n : ℂ) + 1) / 2 - κ} {1 + 2 * (((n : ℂ) + 1) / 2)} z * hpow

/-! ### Continuation formulas -/

/-- **DLMF 13.14.10**, upper sign, on the logarithmic plane:
`𝐌_{κ,μ}(e^{w+πi}) = i e^{μπi} 𝐌_{−κ,μ}(e^w)`, for all `κ`, `μ`, `w`. -/
theorem regularizedWhittakerMLog_add_pi_mul_I (κ μ w : ℂ) :
    regularizedWhittakerMLog κ μ (w + π * I) =
      I * cexp (μ * π * I) * regularizedWhittakerMLog (-κ) μ w := by
  have he : cexp (w + π * I) = -cexp w := by rw [Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  have hc : cexp ((1 / 2 + μ) * (π * I)) = I * cexp (μ * π * I) := by
    have harg : (1 / 2 + μ) * (π * I) = π / 2 * I + μ * π * I := by ring
    have hangle : (π : ℂ) / 2 * I = ((π / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.exp_add, hangle, exp_mul_I]
    simp
  have hk : (1 + 2 * μ) - (1 / 2 + μ - κ) = 1 / 2 + μ - -κ := by ring
  have hexp : cexp (cexp w / 2) * cexp (-cexp w) = cexp (-cexp w / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [regularizedWhittakerMLog_def, regularizedWhittakerMLog_def, he, mul_add (1 / 2 + μ) w,
    Complex.exp_add ((1 / 2 + μ) * w), hc, regularizedHGFun_singleton_eq_exp_mul, neg_neg, hk,
    ← hexp]
  ring

/-- **DLMF 13.14.10**, lower sign, on the logarithmic plane:
`𝐌_{κ,μ}(e^{w−πi}) = −i e^{−μπi} 𝐌_{−κ,μ}(e^w)`, for all `κ`, `μ`, `w`. -/
theorem regularizedWhittakerMLog_sub_pi_mul_I (κ μ w : ℂ) :
    regularizedWhittakerMLog κ μ (w - π * I) =
      -I * cexp (-(μ * π * I)) * regularizedWhittakerMLog (-κ) μ w := by
  have h := regularizedWhittakerMLog_add_pi_mul_I (-κ) μ (w - π * I)
  simp only [sub_add_cancel, neg_neg] at h
  have hc : (-I * cexp (-(μ * π * I))) * (I * cexp (μ * π * I)) = 1 := by
    rw [exp_neg]
    field_simp
    simp
  rw [h, ← mul_assoc, hc, one_mul]

/-- **DLMF 13.14.11** on the logarithmic plane:
`𝐌_{κ,μ}(e^{w+2mπi}) = (−1)^m e^{2mμπi} 𝐌_{κ,μ}(e^w)`, for all `κ`, `μ`, `w` and `m ∈ ℤ`. -/
theorem regularizedWhittakerMLog_add_int_mul_two_pi_mul_I (κ μ w : ℂ) (m : ℤ) :
    regularizedWhittakerMLog κ μ (w + m * (2 * π * I)) =
      (-1 : ℂ) ^ m * cexp (2 * m * μ * π * I) * regularizedWhittakerMLog κ μ w := by
  have he : cexp (w + m * (2 * π * I)) = cexp w := by
    rw [Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hc : cexp ((1 / 2 + μ) * (m * (2 * π * I))) = (-1 : ℂ) ^ m * cexp (2 * m * μ * π * I) := by
    have harg : (1 / 2 + μ) * (m * (2 * π * I)) = m * (π * I) + 2 * m * μ * π * I := by ring
    rw [harg, Complex.exp_add, exp_intCast_mul, exp_pi_mul_I]
  rw [regularizedWhittakerMLog_def, regularizedWhittakerMLog_def, he, mul_add (1 / 2 + μ) w,
    Complex.exp_add ((1 / 2 + μ) * w), hc]
  ring

end Complex
