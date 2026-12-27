/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The sech soliton of the focusing cubic Schrödinger equation

A travelling wave `q(t, x) = p(x - x₀ + 4ξt) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` built from a real
profile `p` with `p'' = 4η²p - 2p³` solves the focusing cubic Schrödinger equation
`i∂ₜq + ∂ₓ²q = -2|q|²q`. The profile `p(y) = 2η sech(2ηy)` satisfies `p'' = 4η²p - 2p³`, so
the sech soliton `q = 2η sech(2η(x - x₀ + 4ξt)) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` is a solution.
The statements are pointwise, with `qₜ` and `qₓₓ` the partial derivatives in `t` and `x`.

## Main statements

* `TauCeti.NLS.differentiableAt_of_travelingWave`,
  `TauCeti.NLS.differentiableAt_deriv_of_travelingWave`: a travelling wave whose profile is
  differentiable near `y = x - x₀ + 4ξt`, with `p'` differentiable at `y`, is twice differentiable
  in `x` at `x`.
* `TauCeti.NLS.focusing_of_travelingWave`: a travelling wave with `p''(y) = 4η²p(y) - 2p(y)³`
  solves `iqₜ + qₓₓ = -2|q|²q` at `(t, x)`.
* `TauCeti.NLS.hasDerivAt_time_of_travelingWave`: the derivative in `t` of a travelling wave,
  `(4ξp'(y) + 4i(η² - ξ²)p(y)) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}`.
* `TauCeti.NLS.hasDerivAt_sechSoliton_profile`, `TauCeti.NLS.hasDerivAt_deriv_sechSoliton_profile`:
  the profile `p(y) = 2η sech(2ηy)` satisfies `p'' = 4η²p - 2p³`.
* `TauCeti.NLS.differentiableAt_of_sechSoliton`,
  `TauCeti.NLS.differentiableAt_deriv_of_sechSoliton`, `TauCeti.NLS.focusing_of_sechSoliton`:
  the corresponding statements for the sech soliton.
* `TauCeti.NLS.hasDerivAt_time_of_sechSoliton`: the sech soliton satisfies
  `qₜ = i(qₓₓ + 2|q|²q)` as a `HasDerivAt` statement in `t`.

## References

* V. E. Zakharov and A. B. Shabat, *Exact theory of two-dimensional self-focusing and
  one-dimensional self-modulation of waves in nonlinear media*, Sov. Phys. JETP 34 (1972), 62–69,
  (6), p. 62.
* M. J. Ablowitz and H. Segur, *Solitons and the Inverse Scattering Transform*, SIAM, 1981,
  (1.4.17)–(1.4.23), pp. 32–33.
-/

public section

open Complex

namespace TauCeti

namespace NLS

variable {p : ℝ → ℝ} {η ξ x₀ φ₀ : ℝ} {q : ℝ → ℝ → ℂ} {t x : ℝ}

/-- The derivative in `x` of a travelling wave. -/
private theorem hasDerivAt_travelingWave {p₁ : ℝ} (hp : HasDerivAt p p₁ (x - x₀ + 4 * ξ * t))
    (hq : ∀ t x, q t x =
      p (x - x₀ + 4 * ξ * t) * cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) :
    HasDerivAt (q t) ((p₁ - 2 * ξ * I * p (x - x₀ + 4 * ξ * t)) *
      cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) x := by
  have hE := ((((hasDerivAt_id' x).const_mul (-2 * ξ)).add_const
    (4 * (η ^ 2 - ξ ^ 2) * t)).add_const φ₀).ofReal_comp.mul_const I |>.cexp
  have hy := ((hasDerivAt_id' x).sub_const x₀).add_const (4 * ξ * t)
  rw [show q t = _ from funext (hq t)]
  refine ((hp.comp x hy).ofReal_comp.mul hE).congr_deriv ?_
  simp only [Function.comp_apply]
  generalize cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) = E
  push_cast
  ring

/-- The second derivative in `x` of a travelling wave. -/
private theorem hasDerivAt_deriv_travelingWave {p₂ : ℝ}
    (hp : ∀ᶠ y in nhds (x - x₀ + 4 * ξ * t), DifferentiableAt ℝ p y)
    (hp' : HasDerivAt (deriv p) p₂ (x - x₀ + 4 * ξ * t))
    (hq : ∀ t x, q t x =
      p (x - x₀ + 4 * ξ * t) * cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) :
    HasDerivAt (deriv (q t)) ((p₂ - 4 * ξ * I * deriv p (x - x₀ + 4 * ξ * t) -
      4 * ξ ^ 2 * p (x - x₀ + 4 * ξ * t)) *
        cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) x := by
  have hE := ((((hasDerivAt_id' x).const_mul (-2 * ξ)).add_const
    (4 * (η ^ 2 - ξ ^ 2) * t)).add_const φ₀).ofReal_comp.mul_const I |>.cexp
  have hy := ((hasDerivAt_id' x).sub_const x₀).add_const (4 * ξ * t)
  -- Near `x`, the derivative is given by the formula of `hasDerivAt_travelingWave`.
  have hd : deriv (q t) =ᶠ[nhds x] fun x ↦ (deriv p (x - x₀ + 4 * ξ * t) -
      2 * ξ * I * p (x - x₀ + 4 * ξ * t)) *
        cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) :=
    (hy.continuousAt.tendsto.eventually hp).mono fun x hx ↦
      (hasDerivAt_travelingWave hx.hasDerivAt hq).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hd
  refine (((hp'.comp x hy).ofReal_comp.sub
    ((hp.self_of_nhds.hasDerivAt.comp x hy).ofReal_comp.const_mul (2 * ξ * I))).mul
      hE).congr_deriv ?_
  simp only [Function.comp_apply, Pi.sub_apply]
  generalize cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) = E
  push_cast
  linear_combination 4 * ξ ^ 2 * p (x - x₀ + 4 * ξ * t) * E * I_sq

/-- A travelling wave `q = p(x - x₀ + 4ξt) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` whose real profile `p`
is differentiable at `x - x₀ + 4ξt` is differentiable in `x` at `x`. -/
theorem differentiableAt_of_travelingWave (hp : DifferentiableAt ℝ p (x - x₀ + 4 * ξ * t))
    (hq : ∀ t x, q t x =
      p (x - x₀ + 4 * ξ * t) * cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) :
    DifferentiableAt ℝ (q t) x :=
  (hasDerivAt_travelingWave hp.hasDerivAt hq).differentiableAt

/-- A travelling wave `q = p(x - x₀ + 4ξt) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` whose real profile `p`
is differentiable near `x - x₀ + 4ξt`, with `p'` differentiable at `x - x₀ + 4ξt`, has a
derivative in `x` that is differentiable at `x`. -/
theorem differentiableAt_deriv_of_travelingWave
    (hp : ∀ᶠ y in nhds (x - x₀ + 4 * ξ * t), DifferentiableAt ℝ p y)
    (hp' : DifferentiableAt ℝ (deriv p) (x - x₀ + 4 * ξ * t))
    (hq : ∀ t x, q t x =
      p (x - x₀ + 4 * ξ * t) * cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) :
    DifferentiableAt ℝ (deriv (q t)) x :=
  (hasDerivAt_deriv_travelingWave hp hp'.hasDerivAt hq).differentiableAt

/-- A travelling wave `q = p(x - x₀ + 4ξt) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` whose real profile `p`
has derivative `p₁` at `y = x - x₀ + 4ξt` has derivative
`(4ξp₁ + 4i(η² - ξ²)p(y)) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` in `t` at `t`. -/
theorem hasDerivAt_time_of_travelingWave {p₁ : ℝ} (hp : HasDerivAt p p₁ (x - x₀ + 4 * ξ * t))
    (hq : ∀ t x, q t x =
      p (x - x₀ + 4 * ξ * t) * cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) :
    HasDerivAt (q · x) ((4 * ξ * p₁ + 4 * (η ^ 2 - ξ ^ 2) * I * p (x - x₀ + 4 * ξ * t)) *
      cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) t := by
  have hE := ((((hasDerivAt_id' t).const_mul (4 * (η ^ 2 - ξ ^ 2))).const_add
    (-2 * ξ * x)).add_const φ₀).ofReal_comp.mul_const I |>.cexp
  have hy := ((hasDerivAt_id' t).const_mul (4 * ξ)).const_add (x - x₀)
  rw [show (q · x) = _ from funext fun s ↦ hq s x]
  refine ((hp.comp t hy).ofReal_comp.mul hE).congr_deriv ?_
  simp only [Function.comp_apply]
  generalize cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) = E
  push_cast
  ring

/-- A travelling wave `q = p(x - x₀ + 4ξt) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` whose real profile `p`
is differentiable near `y = x - x₀ + 4ξt` and satisfies `p''(y) = 4η²p(y) - 2p(y)³` solves the
focusing cubic Schrödinger equation `iqₜ + qₓₓ = -2|q|²q` at `(t, x)`. -/
theorem focusing_of_travelingWave
    (hp : ∀ᶠ y in nhds (x - x₀ + 4 * ξ * t), DifferentiableAt ℝ p y)
    (hp' : HasDerivAt (deriv p)
      (4 * η ^ 2 * p (x - x₀ + 4 * ξ * t) - 2 * p (x - x₀ + 4 * ξ * t) ^ 3) (x - x₀ + 4 * ξ * t))
    (hq : ∀ t x, q t x =
      p (x - x₀ + 4 * ξ * t) * cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) :
    I * deriv (q · x) t + iteratedDeriv 2 (q t) x = -2 * ‖q t x‖ ^ 2 * q t x := by
  -- The derivative in `t` at `x`.
  have ht : deriv (q · x) t = (4 * ξ * deriv p (x - x₀ + 4 * ξ * t) +
      4 * (η ^ 2 - ξ ^ 2) * I * p (x - x₀ + 4 * ξ * t)) *
        cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) :=
    (hasDerivAt_time_of_travelingWave hp.self_of_nhds.hasDerivAt hq).deriv
  -- The second derivative in `x` at `t`.
  have hxx : iteratedDeriv 2 (q t) x = (4 * η ^ 2 * p (x - x₀ + 4 * ξ * t) -
      2 * p (x - x₀ + 4 * ξ * t) ^ 3 - 4 * ξ * I * deriv p (x - x₀ + 4 * ξ * t) -
        4 * ξ ^ 2 * p (x - x₀ + 4 * ξ * t)) *
          cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine (hasDerivAt_deriv_travelingWave hp hp' hq).deriv.trans ?_
    push_cast
    ring
  -- The modulus.
  have hn : (‖q t x‖ : ℂ) ^ 2 = p (x - x₀ + 4 * ξ * t) ^ 2 := by
    rw [hq, norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs, mul_one, ← ofReal_pow,
      sq_abs, ofReal_pow]
  rw [ht, hxx, hn, hq]
  linear_combination 4 * (η ^ 2 - ξ ^ 2) * p (x - x₀ + 4 * ξ * t) *
    cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) * I_sq

/-- The derivative of the profile `p(y) = 2η sech(2ηy)` of the sech soliton. -/
theorem hasDerivAt_sechSoliton_profile (η y : ℝ) :
    HasDerivAt (fun y ↦ 2 * η / Real.cosh (2 * η * y))
      (-(4 * η ^ 2 * Real.sinh (2 * η * y) / Real.cosh (2 * η * y) ^ 2)) y :=
  ((hasDerivAt_const y (2 * η)).div ((hasDerivAt_id' y).const_mul (2 * η)).cosh
    (Real.cosh_pos _).ne').congr_deriv (by field_simp; ring)

/-- The profile `p(y) = 2η sech(2ηy)` of the sech soliton satisfies `p'' = 4η²p - 2p³`. -/
theorem hasDerivAt_deriv_sechSoliton_profile (η y : ℝ) :
    HasDerivAt (deriv fun y ↦ 2 * η / Real.cosh (2 * η * y))
      (4 * η ^ 2 * (2 * η / Real.cosh (2 * η * y)) - 2 * (2 * η / Real.cosh (2 * η * y)) ^ 3)
      y := by
  rw [show (deriv fun y ↦ 2 * η / Real.cosh (2 * η * y)) = _ from
    funext fun y ↦ (hasDerivAt_sechSoliton_profile η y).deriv]
  have hc := (Real.cosh_pos (2 * η * y)).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq (2 * η * y)
  have h := (hasDerivAt_id' y).const_mul (2 * η)
  refine (((h.sinh.const_mul (4 * η ^ 2)).div (h.cosh.pow 2)
    (pow_ne_zero 2 hc)).neg).congr_deriv ?_
  simp only [Pi.pow_apply]
  generalize Real.cosh (2 * η * y) = c at hc hcs ⊢
  generalize Real.sinh (2 * η * y) = s at hcs ⊢
  -- With `c² - s² = 1`, both sides differ by a multiple of `s² + 1 - c²`.
  have hcs' : s ^ 2 + 1 - c ^ 2 = 0 := by linear_combination -hcs
  rw [← sub_eq_zero]
  calc _ = 16 * η ^ 3 * (s ^ 2 + 1 - c ^ 2) / c ^ 3 := by field_simp; ring
    _ = 0 := by rw [hcs', mul_zero, zero_div]

/-- The profile `p(y) = 2η sech(2ηy)` of the sech soliton is differentiable near every point. -/
theorem eventually_differentiableAt_sechSoliton_profile (η y₀ : ℝ) :
    ∀ᶠ y in nhds y₀, DifferentiableAt ℝ (fun y ↦ 2 * η / Real.cosh (2 * η * y)) y :=
  Filter.Eventually.of_forall fun y ↦ (hasDerivAt_sechSoliton_profile η y).differentiableAt

/-- The sech soliton `q = 2η sech(2η(x - x₀ + 4ξt)) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` is
differentiable in `x`. -/
theorem differentiableAt_of_sechSoliton
    (hq : ∀ t x, q t x = (2 * η / Real.cosh (2 * η * (x - x₀ + 4 * ξ * t)) : ℝ) *
      cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) (t x : ℝ) :
    DifferentiableAt ℝ (q t) x :=
  differentiableAt_of_travelingWave (hasDerivAt_sechSoliton_profile η _).differentiableAt hq

/-- The sech soliton `q = 2η sech(2η(x - x₀ + 4ξt)) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` has a derivative
in `x` that is differentiable in `x`. -/
theorem differentiableAt_deriv_of_sechSoliton
    (hq : ∀ t x, q t x = (2 * η / Real.cosh (2 * η * (x - x₀ + 4 * ξ * t)) : ℝ) *
      cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) (t x : ℝ) :
    DifferentiableAt ℝ (deriv (q t)) x :=
  differentiableAt_deriv_of_travelingWave (eventually_differentiableAt_sechSoliton_profile η _)
    (hasDerivAt_deriv_sechSoliton_profile η _).differentiableAt hq

/-- The **sech soliton** `q = 2η sech(2η(x - x₀ + 4ξt)) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` solves the
focusing cubic Schrödinger equation `iqₜ + qₓₓ = -2|q|²q` at every `(t, x)`. -/
theorem focusing_of_sechSoliton
    (hq : ∀ t x, q t x = (2 * η / Real.cosh (2 * η * (x - x₀ + 4 * ξ * t)) : ℝ) *
      cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) (t x : ℝ) :
    I * deriv (q · x) t + iteratedDeriv 2 (q t) x = -2 * ‖q t x‖ ^ 2 * q t x :=
  focusing_of_travelingWave (eventually_differentiableAt_sechSoliton_profile η _)
    (hasDerivAt_deriv_sechSoliton_profile η _) hq

/-- The sech soliton `q = 2η sech(2η(x - x₀ + 4ξt)) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` has derivative
`i(qₓₓ + 2|q|²q)` in `t` at every `(t, x)`: the focusing cubic Schrödinger equation in the form
`qₜ = i(qₓₓ + 2|q|²q)`. -/
theorem hasDerivAt_time_of_sechSoliton
    (hq : ∀ t x, q t x = (2 * η / Real.cosh (2 * η * (x - x₀ + 4 * ξ * t)) : ℝ) *
      cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) (t x : ℝ) :
    HasDerivAt (q · x) (I * (iteratedDeriv 2 (q t) x + 2 * ‖q t x‖ ^ 2 * q t x)) t := by
  have h := focusing_of_sechSoliton hq t x
  refine (hasDerivAt_time_of_travelingWave (hasDerivAt_sechSoliton_profile η _)
    hq).differentiableAt.hasDerivAt.congr_deriv ?_
  linear_combination -I * h + deriv (q · x) t * I_sq

end NLS

end TauCeti
