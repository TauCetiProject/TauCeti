/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louise Anderson-Conway
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Rotation

/-!
# Complex Gaussian integrals on rotated rays

This file develops complex Gaussian integrals of finite exponential polynomials along rotated rays
`e^{iθ} ℝ`, building directly on Mathlib's `integrable_cexp_quadratic` and
`integral_cexp_quadratic`. These are the one-dimensional Gaussian integrals underlying
Chern–Simons (torus-knot) matrix models, where rotating the contour gives convergence at
imaginary coupling `g_s` and normalized expectation values are ratios of such integrals.

For any `g_s : ℂ` and angle `θ : ℝ` with `0 < (e^{2iθ} / g_s).re`, a rotated integral factors as
the `θ`-dependent prefactor `e^{iθ} (π / (e^{2iθ} / g_s))^(1/2)` times a `θ`-independent finite
exponential sum. As a consequence, the prefactor is constant on each connected component of the
slit-plane domain, single integrals are constant on each connected subset of the convergence domain
`{θ : ℝ | 0 < (e^{2iθ} / g_s).re}`, and the common prefactor cancels in ratios of two rotated
integrals evaluated at any two angles satisfying `0 < (e^{2iθ} / g_s).re` (even across distinct
connected components). Independently of the factorization, shifting `θ ↦ θ + π` negates both the
prefactor and the rotated integral for all `g_s` and `θ`, and the mirror quarter turn
`(g_s, θ) ↦ (-g_s, θ + π / 2)` multiplies the prefactor by `I` and transforms the integral
accordingly.

## Main definitions and results

* `Ne.pi_div_cpow_one_half_ne_zero`: nonvanishing of `(π / a) ^ (1 / 2)` whenever `a ≠ 0`.
* `TauCeti.differentiableOn_pi_div_cpow_mul_cexp`: holomorphicity of
  `(a, b) ↦ (π / a) ^ (1 / 2) * exp (b ^ 2 / (4 * a))` on `Complex.slitPlane × ℂ`.
* `Finset.integrable_cexp_neg_mul_sq_mul_sum` and `Finset.integral_cexp_neg_mul_sq_mul_sum`:
  integrability and evaluation of complex Gaussian integrals against finite exponential
  polynomials.
* `Finset.rotatedExpPolyGaussian`, `Finset.rotatedExpPolyGaussian_def`, and
  `Finset.integrable_rotatedExpPolyGaussian`: the rotated-ray Gaussian integral
  `e^{iθ} ∫_ℝ exp (-(e^{2iθ} / g_s) y^2) ∑ j ∈ s, c j * exp (b j * e^{iθ} y) dy` and integrability
  of its integrand when `0 < (e^{2iθ} / g_s).re`.
* `Complex.rotatedGaussianPrefactor`, `Complex.rotatedGaussianPrefactor_def`,
  `Complex.rotatedGaussianPrefactor_sq`, `Complex.rotatedGaussianPrefactor_eq_zero_iff`, and
  `Ne.rotatedGaussianPrefactor_ne_zero`: the `θ`-dependent rotated Gaussian prefactor, its square
  identity `(g_s.rotatedGaussianPrefactor θ) ^ 2 = π * g_s`, and its vanishing criterion.
* `Complex.rotatedGaussianPrefactor_add_pi`, `Complex.rotatedGaussianPrefactor_neg_add_pi_div_two`,
  `Finset.rotatedExpPolyGaussian_add_pi`, `Finset.rotatedExpPolyGaussian_neg_add_pi_div_two`, and
  `Complex.exp_two_I_mul_add_pi_div_two_div_neg`: half-turn and mirror quarter-turn symmetries.
* `IsPreconnected.rotatedGaussianPrefactor_eq`: constancy of the rotated Gaussian prefactor on
  connected subsets of `{θ : ℝ | e^{2iθ} / g_s ∈ Complex.slitPlane}`.
* `Finset.rotatedExpPolyGaussian_eq_rotatedGaussianPrefactor_mul_sum`: closed-form factorization
  `g_s.rotatedGaussianPrefactor θ * ∑ j ∈ s, c j * exp (b j ^ 2 * g_s / 4)` when
  `0 < (e^{2iθ} / g_s).re`.
* `Finset.rotatedExpPolyGaussian_eq_of_isPreconnected`: constancy of a single rotated integral on
  any connected subset of `{θ : ℝ | 0 < (e^{2iθ} / g_s).re}`.
* `Finset.rotatedExpPolyGaussian_div_eq_div`: agreement of ratios of two rotated
  exponential-polynomial Gaussian integrals at any two angles with `0 < (e^{2iθ} / g_s).re`,
  without requiring them to lie in the same connected component.
* `Complex.exp_two_I_mul_neg_pi_div_four_div_neg_mul_I` and
  `LT.lt.re_exp_two_I_mul_neg_pi_div_four_div_neg_mul_I_pos`: exact evaluation
  `exp (2 * I * (-π / 4)) / (-t * I) = t⁻¹` for all `t : ℂ` and positivity of its real part for
  real `t > 0`.

## References

* A. Brini, B. Eynard, M. Mariño, *Torus knots and mirror symmetry*, Ann. Henri Poincaré 13
  (2012), 1873–1910 (`arXiv:1105.2012`), Section 4, equations (4.1)–(4.2).
-/

public section

noncomputable section

open MeasureTheory Complex Finset

/-! ### Prefactor properties and holomorphicity -/

namespace Ne

/-- The Gaussian prefactor `(π / a) ^ (1 / 2)` is nonzero whenever `a ≠ 0`. -/
theorem pi_div_cpow_one_half_ne_zero {a : ℂ} (ha : a ≠ 0) :
    ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hpi : (Real.pi : ℂ) / a ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ha
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)

end Ne

namespace TauCeti

/-- Holomorphicity of `(a, b) ↦ (π / a) ^ (1 / 2) * exp (b ^ 2 / (4 * a))` on
`Complex.slitPlane × ℂ` (in particular on `{a | 0 < a.re} × ℂ`). -/
theorem differentiableOn_pi_div_cpow_mul_cexp :
    DifferentiableOn ℂ
      (fun p : ℂ × ℂ =>
        ((Real.pi : ℂ) / p.1) ^ (1 / 2 : ℂ) * Complex.exp (p.2 ^ 2 / (4 * p.1)))
      {p : ℂ × ℂ | p.1 ∈ Complex.slitPlane} := by
  intro p hp
  have ha : p.1 ≠ 0 := Complex.slitPlane_ne_zero hp
  have hdiv : DifferentiableAt ℂ (fun q : ℂ × ℂ => (Real.pi : ℂ) / q.1) p := by
    fun_prop (disch := exact ha)
  have hpref :
      DifferentiableAt ℂ (fun q : ℂ × ℂ => ((Real.pi : ℂ) / q.1) ^ (1 / 2 : ℂ)) p :=
    hdiv.cpow_const (TauCeti.ofReal_div_mem_slitPlane Real.pi_pos hp)
  have hexp : DifferentiableAt ℂ (fun q : ℂ × ℂ => Complex.exp (q.2 ^ 2 / (4 * q.1))) p := by
    have hmul : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2 ^ 2 * (4 * q.1)⁻¹) p := by
      fun_prop (disch := exact mul_ne_zero (by norm_num) ha)
    simpa only [div_eq_mul_inv] using hmul.cexp
  exact (hpref.mul hexp).differentiableWithinAt

end TauCeti

/-! ### Finite exponential polynomials and rotated-ray integrals -/

private lemma cexp_neg_mul_sq_mul_sum_eq {ι : Type*} (s : Finset ι) (c b : ι → ℂ) (a : ℂ) :
    (fun y : ℝ => Complex.exp (-a * (y : ℂ) ^ 2) *
      ∑ j ∈ s, c j * Complex.exp (b j * (y : ℂ))) =
    fun y : ℝ => ∑ j ∈ s, c j * Complex.exp ((-a) * (y : ℂ) ^ 2 + b j * (y : ℂ) + 0) := by
  ext y
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_zero, Complex.exp_add]
  ring

private lemma rotatedExpPolyGaussian_integrand_eq {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    (g_s : ℂ) (θ : ℝ) :
    (fun y : ℝ =>
      Complex.exp (-(Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s) * (y : ℂ) ^ 2) *
        ∑ j ∈ s, c j * Complex.exp (b j * (Complex.exp (Complex.I * (θ : ℂ)) * (y : ℂ)))) =
    fun y : ℝ =>
      Complex.exp (-(Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s) * (y : ℂ) ^ 2) *
        ∑ j ∈ s, c j * Complex.exp ((b j * Complex.exp (Complex.I * (θ : ℂ))) * (y : ℂ)) := by
  ext y
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (c j * Complex.exp ·) (mul_assoc _ _ _).symm

namespace Finset

/-- Integrability of `y ↦ exp (-a * y^2) * ∑ j ∈ s, c j * exp (b j * y)` for `0 < a.re`. -/
theorem integrable_cexp_neg_mul_sq_mul_sum {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    {a : ℂ} (ha : 0 < a.re) :
    Integrable (fun y : ℝ => Complex.exp (-a * (y : ℂ) ^ 2) *
      ∑ j ∈ s, c j * Complex.exp (b j * (y : ℂ))) volume := by
  rw [cexp_neg_mul_sq_mul_sum_eq]
  exact MeasureTheory.integrable_finsetSum s fun j _ =>
    (integrable_cexp_quadratic ha (b j) 0).const_mul (c j)

/-- Exact evaluation of `∫ y : ℝ, exp (-a * y^2) * ∑ j ∈ s, c j * exp (b j * y)`
for `0 < a.re`. -/
theorem integral_cexp_neg_mul_sq_mul_sum {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    {a : ℂ} (ha : 0 < a.re) :
    ∫ y : ℝ,
        Complex.exp (-a * (y : ℂ) ^ 2) * ∑ j ∈ s, c j * Complex.exp (b j * (y : ℂ)) =
      ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) *
        ∑ j ∈ s, c j * Complex.exp (b j ^ 2 / (4 * a)) := by
  have hneg : (-a).re < 0 := by simpa using ha
  rw [cexp_neg_mul_sq_mul_sum_eq, MeasureTheory.integral_finsetSum s fun j _ =>
    (integrable_cexp_quadratic ha (b j) 0).const_mul (c j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_cexp_quadratic hneg (b j) 0]
  simp only [neg_neg, zero_sub, mul_neg, div_neg]
  ring

/-- The rotated-ray exponential-polynomial Gaussian integral
`e^{iθ} ∫_ℝ exp (-(e^{2iθ} / g_s) y^2) ∑ j ∈ s, c j * exp (b j * e^{iθ} y) dy`. -/
def rotatedExpPolyGaussian {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    (g_s : ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) *
    ∫ y : ℝ, Complex.exp (-(Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s) * (y : ℂ) ^ 2) *
      ∑ j ∈ s, c j * Complex.exp (b j * (Complex.exp (Complex.I * (θ : ℂ)) * (y : ℂ)))

/-- Public defining equation of `Finset.rotatedExpPolyGaussian`. -/
theorem rotatedExpPolyGaussian_def {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    (g_s : ℂ) (θ : ℝ) :
    s.rotatedExpPolyGaussian c b g_s θ =
      Complex.exp (Complex.I * (θ : ℂ)) *
        ∫ y : ℝ, Complex.exp (-(Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s) * (y : ℂ) ^ 2) *
          ∑ j ∈ s, c j * Complex.exp (b j * (Complex.exp (Complex.I * (θ : ℂ)) * (y : ℂ))) :=
  (rfl)

/-- Integrability of the integrand of `Finset.rotatedExpPolyGaussian` when
`0 < (exp (2 * I * θ) / g_s).re`. -/
theorem integrable_rotatedExpPolyGaussian {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    {g_s : ℂ} {θ : ℝ} (hre : 0 < (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s).re) :
    Integrable
      (fun y : ℝ =>
        Complex.exp (-(Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s) * (y : ℂ) ^ 2) *
          ∑ j ∈ s, c j * Complex.exp (b j * (Complex.exp (Complex.I * (θ : ℂ)) * (y : ℂ))))
      volume := by
  rw [rotatedExpPolyGaussian_integrand_eq]
  exact s.integrable_cexp_neg_mul_sq_mul_sum c (fun j => b j * Complex.exp (Complex.I * (θ : ℂ)))
    hre

end Finset

namespace Complex

/-- The `θ`-dependent rotated Gaussian prefactor `e^{iθ} (π / (e^{2iθ} / g_s)) ^ (1 / 2)`. -/
def rotatedGaussianPrefactor (g_s : ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) *
    ((Real.pi : ℂ) / (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s)) ^ (1 / 2 : ℂ)

/-- Public defining equation of `Complex.rotatedGaussianPrefactor`. -/
theorem rotatedGaussianPrefactor_def (g_s : ℂ) (θ : ℝ) :
    g_s.rotatedGaussianPrefactor θ =
      Complex.exp (Complex.I * (θ : ℂ)) *
        ((Real.pi : ℂ) / (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s)) ^ (1 / 2 : ℂ) :=
  (rfl)

/-- The square of `g_s.rotatedGaussianPrefactor θ` is the `θ`-independent constant `π * g_s`
for every `g_s : ℂ` and `θ : ℝ`. -/
@[simp]
theorem rotatedGaussianPrefactor_sq (g_s : ℂ) (θ : ℝ) :
    (g_s.rotatedGaussianPrefactor θ) ^ 2 = (Real.pi : ℂ) * g_s := by
  rw [rotatedGaussianPrefactor_def, mul_pow, one_div, Complex.cpow_ofNat_inv_pow,
    mul_assoc (2 : ℂ), Complex.exp_ofNat_mul, div_div_eq_mul_div]
  field_simp [Complex.exp_ne_zero _]

/-- `g_s.rotatedGaussianPrefactor θ` vanishes if and only if `g_s = 0`. -/
@[simp]
theorem rotatedGaussianPrefactor_eq_zero_iff (g_s : ℂ) (θ : ℝ) :
    g_s.rotatedGaussianPrefactor θ = 0 ↔ g_s = 0 := by
  rw [rotatedGaussianPrefactor_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
    Complex.cpow_eq_zero_iff]
  constructor
  · rintro ⟨h, _⟩
    by_contra hg
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (div_ne_zero (Complex.exp_ne_zero _) hg) h
  · rintro rfl
    exact ⟨by simp, by norm_num⟩

/-- Shifting `θ ↦ θ + π` negates `Complex.rotatedGaussianPrefactor`. -/
@[simp]
theorem rotatedGaussianPrefactor_add_pi (g_s : ℂ) (θ : ℝ) :
    g_s.rotatedGaussianPrefactor (θ + Real.pi) = -g_s.rotatedGaussianPrefactor θ := by
  rw [rotatedGaussianPrefactor_def, rotatedGaussianPrefactor_def]
  push_cast
  rw [Complex.exp_I_mul_add_pi, Complex.exp_two_I_mul_add_pi, neg_mul]

/-- Mirror quarter-turn symmetry: replacing `(g_s, θ) ↦ (-g_s, θ + π / 2)` preserves
`exp (2 * I * θ) / g_s` identically. -/
theorem exp_two_I_mul_add_pi_div_two_div_neg (g_s : ℂ) (θ : ℝ) :
    Complex.exp (2 * Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ)) / (-g_s) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s := by
  push_cast
  rw [Complex.exp_two_I_mul_add_pi_div_two, neg_div_neg_eq]

/-- Mirror quarter-turn transformation of `Complex.rotatedGaussianPrefactor`: replacing
`(g_s, θ) ↦ (-g_s, θ + π / 2)` multiplies the prefactor by `I`. -/
@[simp]
theorem rotatedGaussianPrefactor_neg_add_pi_div_two (g_s : ℂ) (θ : ℝ) :
    (-g_s).rotatedGaussianPrefactor (θ + Real.pi / 2) =
      Complex.I * g_s.rotatedGaussianPrefactor θ := by
  rw [rotatedGaussianPrefactor_def, rotatedGaussianPrefactor_def,
    g_s.exp_two_I_mul_add_pi_div_two_div_neg θ]
  push_cast
  rw [Complex.exp_I_mul_add_pi_div_two, mul_assoc]

/-- Continuity of `g_s.rotatedGaussianPrefactor` on
`{θ : ℝ | exp (2 * I * θ) / g_s ∈ Complex.slitPlane}`. -/
theorem continuousOn_rotatedGaussianPrefactor (g_s : ℂ) :
    ContinuousOn g_s.rotatedGaussianPrefactor
      {θ : ℝ | Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s ∈ Complex.slitPlane} := by
  have hdef : g_s.rotatedGaussianPrefactor = fun θ : ℝ =>
      Complex.exp (Complex.I * (θ : ℂ)) *
        ((Real.pi : ℂ) / (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s)) ^ (1 / 2 : ℂ) :=
    funext fun θ => rotatedGaussianPrefactor_def g_s θ
  rw [hdef]
  intro θ hθ
  have h1 : ContinuousAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) θ := by fun_prop
  have hden : ContinuousAt (fun t : ℝ => Complex.exp (2 * Complex.I * (t : ℂ)) / g_s) θ := by
    fun_prop
  have h2 : ContinuousAt
      (fun t : ℝ => (Real.pi : ℂ) / (Complex.exp (2 * Complex.I * (t : ℂ)) / g_s)) θ :=
    continuousAt_const.div hden (Complex.slitPlane_ne_zero hθ)
  have h3 : ContinuousAt
      (fun t : ℝ =>
        ((Real.pi : ℂ) / (Complex.exp (2 * Complex.I * (t : ℂ)) / g_s)) ^ (1 / 2 : ℂ)) θ :=
    h2.cpow continuousAt_const (TauCeti.ofReal_div_mem_slitPlane Real.pi_pos hθ)
  exact (h1.mul h3).continuousWithinAt

end Complex

namespace Ne

/-- The rotated Gaussian prefactor is nonzero whenever `g_s ≠ 0`. -/
theorem rotatedGaussianPrefactor_ne_zero {g_s : ℂ} (hg : g_s ≠ 0) (θ : ℝ) :
    g_s.rotatedGaussianPrefactor θ ≠ 0 := by
  simpa [Complex.rotatedGaussianPrefactor_eq_zero_iff] using hg

end Ne

namespace IsPreconnected

/-- Prefactor constancy on connected subsets of the slit-plane domain: on any preconnected
subset `S` of `{θ : ℝ | exp (2 * I * θ) / g_s ∈ Complex.slitPlane}`, the prefactor
`g_s.rotatedGaussianPrefactor θ` is constant. -/
theorem rotatedGaussianPrefactor_eq {g_s : ℂ} {S : Set ℝ}
    (hS : IsPreconnected S)
    (hsub : S ⊆ {θ : ℝ | Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s ∈ Complex.slitPlane})
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ S) (h₂ : θ₂ ∈ S) :
    g_s.rotatedGaussianPrefactor θ₁ = g_s.rotatedGaussianPrefactor θ₂ := by
  have hg : g_s ≠ 0 := by
    intro h
    have := Complex.slitPlane_ne_zero (hsub h₁)
    simp [h] at this
  have hne : g_s.rotatedGaussianPrefactor θ₁ ≠ 0 := hg.rotatedGaussianPrefactor_ne_zero θ₁
  have heq := hS.eq_of_sq_eq (g_s.continuousOn_rotatedGaussianPrefactor.mono hsub)
    continuousOn_const
    (fun θ _ => by simp only [Pi.pow_apply, Complex.rotatedGaussianPrefactor_sq])
    (fun _ => hne) h₁ rfl
  exact (heq h₂).symm

end IsPreconnected

namespace Finset

/-- Closed-form factorization of `Finset.rotatedExpPolyGaussian` into
`Complex.rotatedGaussianPrefactor` times the `θ`-independent finite sum
`∑ j ∈ s, c j * exp (b j ^ 2 * g_s / 4)` when `0 < (exp (2 * I * θ) / g_s).re`. -/
theorem rotatedExpPolyGaussian_eq_rotatedGaussianPrefactor_mul_sum {ι : Type*}
    (s : Finset ι) (c b : ι → ℂ)
    {g_s : ℂ} {θ : ℝ} (hre : 0 < (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s).re) :
    s.rotatedExpPolyGaussian c b g_s θ =
      g_s.rotatedGaussianPrefactor θ * ∑ j ∈ s, c j * Complex.exp (b j ^ 2 * g_s / 4) := by
  rw [rotatedExpPolyGaussian_def, Complex.rotatedGaussianPrefactor_def,
    rotatedExpPolyGaussian_integrand_eq,
    s.integral_cexp_neg_mul_sq_mul_sum c (fun j => b j * Complex.exp (Complex.I * (θ : ℂ))) hre,
    ← mul_assoc]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (c j * Complex.exp ·) ?_
  have hgne : g_s ≠ 0 := by intro h; simp [h] at hre
  rw [mul_pow, mul_assoc (2 : ℂ), Complex.exp_ofNat_mul]
  field_simp [Complex.exp_ne_zero _, hgne]

/-- Shifting `θ ↦ θ + π` negates `Finset.rotatedExpPolyGaussian` for all `g_s` and `θ`. -/
@[simp]
theorem rotatedExpPolyGaussian_add_pi {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    (g_s : ℂ) (θ : ℝ) :
    s.rotatedExpPolyGaussian c b g_s (θ + Real.pi) = -s.rotatedExpPolyGaussian c b g_s θ := by
  rw [rotatedExpPolyGaussian_def, rotatedExpPolyGaussian_def]
  push_cast
  rw [Complex.exp_I_mul_add_pi, Complex.exp_two_I_mul_add_pi, neg_mul]
  refine congrArg (-(Complex.exp (Complex.I * (θ : ℂ)) * ·)) ?_
  rw [← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Complex.ofReal_neg, neg_sq, mul_neg, neg_mul, neg_neg]

/-- Mirror quarter-turn transformation of `Finset.rotatedExpPolyGaussian`: replacing
`(g_s, θ) ↦ (-g_s, θ + π / 2)` multiplies the integral by `I` and rotates the linear exponents
`b j ↦ I * b j`. -/
@[simp]
theorem rotatedExpPolyGaussian_neg_add_pi_div_two {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    (g_s : ℂ) (θ : ℝ) :
    s.rotatedExpPolyGaussian c b (-g_s) (θ + Real.pi / 2) =
      Complex.I * s.rotatedExpPolyGaussian c (fun j => Complex.I * b j) g_s θ := by
  rw [rotatedExpPolyGaussian_def, rotatedExpPolyGaussian_def,
    g_s.exp_two_I_mul_add_pi_div_two_div_neg θ]
  push_cast
  rw [Complex.exp_I_mul_add_pi_div_two, mul_assoc]
  refine congrArg (fun x => Complex.I * (Complex.exp (Complex.I * (θ : ℂ)) * x)) ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (c j * Complex.exp ·) ?_
  ring

/-- Single-integral contour-rotation invariance on connected components: on any preconnected
subset `S` of the convergence domain `{θ : ℝ | 0 < (exp (2 * I * θ) / g_s).re}`, the rotated
integral `s.rotatedExpPolyGaussian c b g_s θ` is constant. -/
theorem rotatedExpPolyGaussian_eq_of_isPreconnected {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    {g_s : ℂ} {S : Set ℝ} (hS : IsPreconnected S)
    (hsub : S ⊆ {θ : ℝ | 0 < (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s).re})
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ S) (h₂ : θ₂ ∈ S) :
    s.rotatedExpPolyGaussian c b g_s θ₁ = s.rotatedExpPolyGaussian c b g_s θ₂ := by
  rw [s.rotatedExpPolyGaussian_eq_rotatedGaussianPrefactor_mul_sum c b (hsub h₁),
    s.rotatedExpPolyGaussian_eq_rotatedGaussianPrefactor_mul_sum c b (hsub h₂),
    hS.rotatedGaussianPrefactor_eq
      (fun θ hθ => Complex.mem_slitPlane_iff.mpr (Or.inl (hsub hθ))) h₁ h₂]

/-- Ratio invariance across admissible angles: the ratio of two rotated exponential-polynomial
Gaussian integrals agrees at any two angles `θ₁, θ₂` satisfying `0 < (exp (2 * I * θᵢ) / g_s).re`,
without requiring `θ₁` and `θ₂` to lie in the same connected component. -/
theorem rotatedExpPolyGaussian_div_eq_div {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (c₁ b₁ : ι₁ → ℂ)
    (s₂ : Finset ι₂) (c₂ b₂ : ι₂ → ℂ) {g_s : ℂ} {θ₁ θ₂ : ℝ}
    (hre₁ : 0 < (Complex.exp (2 * Complex.I * (θ₁ : ℂ)) / g_s).re)
    (hre₂ : 0 < (Complex.exp (2 * Complex.I * (θ₂ : ℂ)) / g_s).re) :
    s₁.rotatedExpPolyGaussian c₁ b₁ g_s θ₁ /
        s₂.rotatedExpPolyGaussian c₂ b₂ g_s θ₁ =
      s₁.rotatedExpPolyGaussian c₁ b₁ g_s θ₂ /
        s₂.rotatedExpPolyGaussian c₂ b₂ g_s θ₂ := by
  have hg : g_s ≠ 0 := by intro h; simp [h] at hre₁
  rw [s₁.rotatedExpPolyGaussian_eq_rotatedGaussianPrefactor_mul_sum c₁ b₁ hre₁,
    s₂.rotatedExpPolyGaussian_eq_rotatedGaussianPrefactor_mul_sum c₂ b₂ hre₁,
    s₁.rotatedExpPolyGaussian_eq_rotatedGaussianPrefactor_mul_sum c₁ b₁ hre₂,
    s₂.rotatedExpPolyGaussian_eq_rotatedGaussianPrefactor_mul_sum c₂ b₂ hre₂,
    mul_div_mul_left _ _ (hg.rotatedGaussianPrefactor_ne_zero θ₁),
    mul_div_mul_left _ _ (hg.rotatedGaussianPrefactor_ne_zero θ₂)]

end Finset

namespace Complex

/-- For every `t : ℂ`, `exp (2 * I * (-π / 4)) / -(t * I) = t⁻¹`. -/
@[simp]
theorem exp_two_I_mul_neg_pi_div_four_div_neg_mul_I (t : ℂ) :
    Complex.exp (2 * Complex.I * (-(Real.pi : ℂ) / 4)) / -(t * Complex.I) = t⁻¹ := by
  have hexp : Complex.exp (2 * Complex.I * (-(Real.pi : ℂ) / 4)) = -Complex.I := by
    rw [show 2 * Complex.I * (-(Real.pi : ℂ) / 4) = -(Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_neg_pi_div_two_mul_I]
  rw [hexp, neg_div_neg_eq, div_mul_eq_div_div_swap, div_self Complex.I_ne_zero, one_div]

end Complex

namespace LT.lt

/-- For negative imaginary coupling `g_s = -t * I` with `t > 0`, the angle `θ = -π / 4` satisfies
the convergence condition `0 < (exp (2 * I * θ) / g_s).re` used by the integral evaluations. -/
theorem re_exp_two_I_mul_neg_pi_div_four_div_neg_mul_I_pos {t : ℝ} (ht : 0 < t) :
    0 < (Complex.exp (2 * Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) /
      (-(t : ℂ) * Complex.I)).re := by
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul,
    Complex.exp_two_I_mul_neg_pi_div_four_div_neg_mul_I, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mpr ht

end LT.lt

end
