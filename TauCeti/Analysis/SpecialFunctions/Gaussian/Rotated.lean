/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louise Anderson-Conway
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Field
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Complex Gaussian integrals on rotated rays

This file develops complex Gaussian integrals of finite exponential polynomials along rotated rays
`e^{iθ} ℝ`, building directly on Mathlib's `integrable_cexp_quadratic` and
`integral_cexp_quadratic` (corresponding to `§1.1` of `TauCetiRoadmap/ChernSimonsMatrixModels`).

## Main definitions and results

* `TauCeti.gaussianPrefactor_ne_zero` and `TauCeti.differentiableOn_gaussianEval`:
  nonvanishing and holomorphicity of `(a, b) ↦ (π / a)^(1/2) * exp (b^2 / (4 * a))` on
  `Complex.slitPlane × ℂ`.
* `TauCeti.integrable_cexp_neg_mul_sq_mul_sum` and `TauCeti.integral_cexp_neg_mul_sq_mul_sum`:
  linearity of complex Gaussian integrals over finite exponential polynomials.
* `TauCeti.rotatedExpPolyGaussian`: the rotated-ray Gaussian integral
  `e^{iθ} ∫_ℝ exp (-(e^{2iθ} / g_s) y^2) ∑ j ∈ s, c j * exp (b j * e^{iθ} y) dy`.
* `TauCeti.rotatedExpPolyGaussian_eq_on_isPreconnected`: invariance of a single rotated integral on
  any connected subset of `{θ : ℝ | 0 < (e^{2iθ} / g_s).re}`.
* `TauCeti.rotatedExpPolyGaussian_add_pi`: shifting `θ ↦ θ + π` negates the integral
  unconditionally.
* `TauCeti.rotatedExpPolyGaussian_div_eq`: unconditional independence of ratios of two rotated
  exponential-polynomial Gaussian integrals from the admissible angle `θ`.
* `TauCeti.exp_two_I_mul_add_pi_div_two_div_neg`: mirror quarter-turn invariance
  `(g_s, θ) ↦ (-g_s, θ + π/2)`.
* `TauCeti.re_exp_two_I_mul_neg_pi_div_four_div_neg_mul_I_pos`: Stokes-ray convergence check at
  `θ = -π/4` for any negative imaginary coupling `-t * i` (`t > 0`).

## References

* A. Brini, B. Eynard, M. Mariño, *Torus knots and mirror symmetry*, Ann. Henri Poincaré 13
  (2012), 1873–1910 (`arXiv:1105.2012`), Section 4, equations (4.1)–(4.2) (using the opposite
  sign convention `g_s = +2πi / (k + N)` compared to `ChernSimonsMatrixModels`).
-/

public section

namespace TauCeti

noncomputable section

open MeasureTheory Complex Finset

/-! ### Prefactor properties and holomorphicity -/

/-- The Gaussian prefactor `(π / a)^(1/2)` is nonzero whenever `a ≠ 0`. -/
theorem gaussianPrefactor_ne_zero {a : ℂ} (ha : a ≠ 0) :
    ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hpi : (Real.pi : ℂ) / a ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ha
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)

/-- Holomorphicity of `(a, b) ↦ (π / a)^(1/2) * exp (b^2 / (4 * a))` on
`Complex.slitPlane × ℂ` (in particular on `{a | 0 < a.re} × ℂ`). -/
theorem differentiableOn_gaussianEval :
    DifferentiableOn ℂ
      (fun p : ℂ × ℂ =>
        ((Real.pi : ℂ) / p.1) ^ (1 / 2 : ℂ) * Complex.exp (p.2 ^ 2 / (4 * p.1)))
      {p : ℂ × ℂ | p.1 ∈ Complex.slitPlane} := by
  intro p hp
  have ha : p.1 ≠ 0 := Complex.slitPlane_ne_zero hp
  have hdiv : DifferentiableAt ℂ (fun q : ℂ × ℂ => (Real.pi : ℂ) / q.1) p :=
    ((differentiableAt_const (Real.pi : ℂ)).div differentiableAt_id ha).comp
      p differentiableAt_fst
  have hpref :
      DifferentiableAt ℂ (fun q : ℂ × ℂ => ((Real.pi : ℂ) / q.1) ^ (1 / 2 : ℂ)) p :=
    hdiv.cpow_const (ofReal_div_mem_slitPlane Real.pi_pos hp)
  have hinv4a : DifferentiableAt ℂ (fun q : ℂ × ℂ => (4 * q.1)⁻¹) p :=
    (differentiableAt_inv (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha)).comp p
      (((differentiableAt_const (4 : ℂ)).mul differentiableAt_id).comp p differentiableAt_fst)
  have hb2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2 ^ 2) p :=
    differentiableAt_snd.pow 2
  have hexp : DifferentiableAt ℂ (fun q : ℂ × ℂ => Complex.exp (q.2 ^ 2 / (4 * q.1))) p := by
    have hmul : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2 ^ 2 * (4 * q.1)⁻¹) p :=
      hb2.mul hinv4a
    simpa only [div_eq_mul_inv] using hmul.cexp
  exact (hpref.mul hexp).differentiableWithinAt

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
  rw [integral_const_mul, integral_cexp_quadratic hneg (b j) 0, neg_neg, zero_sub, mul_neg,
    div_neg, neg_neg]
  ring

/-- The rotated-ray exponential-polynomial Gaussian integral
`e^{iθ} ∫_ℝ exp (-(e^{2iθ} / g_s) y^2) ∑ j ∈ s, c j * exp (b j * e^{iθ} y) dy`. -/
def rotatedExpPolyGaussian {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    (g_s : ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) *
    ∫ y : ℝ, Complex.exp (-(Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s) * (y : ℂ) ^ 2) *
      ∑ j ∈ s, c j * Complex.exp (b j * (Complex.exp (Complex.I * (θ : ℂ)) * (y : ℂ)))

/-- The `θ`-dependent rotated Gaussian prefactor `e^{iθ} (π / (e^{2iθ} / g_s))^(1/2)`. -/
def rotatedGaussianPrefactor (g_s : ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) *
    ((Real.pi : ℂ) / (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s)) ^ (1 / 2 : ℂ)

/-- Closed-form factorization of `rotatedExpPolyGaussian` into `rotatedGaussianPrefactor` times a
`θ`-independent finite sum `∑ j ∈ s, c j * exp (b j ^ 2 * g_s / 4)`. -/
theorem rotatedExpPolyGaussian_eq {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    {g_s : ℂ} {θ : ℝ} (hre : 0 < (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s).re) :
    rotatedExpPolyGaussian s c b g_s θ =
      rotatedGaussianPrefactor g_s θ * ∑ j ∈ s, c j * Complex.exp (b j ^ 2 * g_s / 4) := by
  unfold rotatedExpPolyGaussian rotatedGaussianPrefactor
  have hrew : (fun y : ℝ =>
      Complex.exp (-(Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s) * (y : ℂ) ^ 2) *
        ∑ j ∈ s, c j * Complex.exp (b j * (Complex.exp (Complex.I * (θ : ℂ)) * (y : ℂ)))) =
      fun y : ℝ =>
      Complex.exp (-(Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s) * (y : ℂ) ^ 2) *
        ∑ j ∈ s, c j *
          Complex.exp ((b j * Complex.exp (Complex.I * (θ : ℂ))) * (y : ℂ)) := by
    ext y
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (c j * Complex.exp ·) (mul_assoc _ _ _).symm
  rw [hrew,
    integral_cexp_neg_mul_sq_mul_sum s c (fun j => b j * Complex.exp (Complex.I * (θ : ℂ))) hre,
    ← mul_assoc]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (c j * Complex.exp ·) ?_
  have hgne : g_s ≠ 0 := by intro h; simp [h] at hre
  rw [mul_pow, mul_assoc (2 : ℂ), Complex.exp_ofNat_mul]
  field_simp [Complex.exp_ne_zero _, hgne]

/-- The rotated Gaussian prefactor is nonzero whenever `g_s ≠ 0`. -/
theorem rotatedGaussianPrefactor_ne_zero {g_s : ℂ} (hg : g_s ≠ 0) (θ : ℝ) :
    rotatedGaussianPrefactor g_s θ ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _)
    (gaussianPrefactor_ne_zero (div_ne_zero (Complex.exp_ne_zero _) hg))

/-- The square of `rotatedGaussianPrefactor g_s θ` is the `θ`-independent constant `π * g_s`
whenever `g_s ≠ 0`. -/
theorem rotatedGaussianPrefactor_sq {g_s : ℂ} (hg : g_s ≠ 0) (θ : ℝ) :
    (rotatedGaussianPrefactor g_s θ) ^ 2 = (Real.pi : ℂ) * g_s := by
  unfold rotatedGaussianPrefactor
  rw [mul_pow, one_div, Complex.cpow_ofNat_inv_pow, mul_assoc (2 : ℂ), Complex.exp_ofNat_mul]
  field_simp [Complex.exp_ne_zero _, hg]

private lemma exp_I_mul_add_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
  push_cast
  rw [show Complex.I * ((θ : ℂ) + Real.pi) = Complex.I * θ + Real.pi * Complex.I by ring,
    Complex.exp_add_pi_mul_I]

private lemma exp_two_I_mul_add_pi (θ : ℝ) :
    Complex.exp (2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by
  push_cast
  rw [show 2 * Complex.I * ((θ : ℂ) + Real.pi) =
        2 * Complex.I * θ + 2 * Real.pi * Complex.I by ring]
  exact Complex.exp_periodic _

/-- Shifting `θ ↦ θ + π` negates `rotatedGaussianPrefactor`. -/
theorem rotatedGaussianPrefactor_add_pi (g_s : ℂ) (θ : ℝ) :
    rotatedGaussianPrefactor g_s (θ + Real.pi) = -rotatedGaussianPrefactor g_s θ := by
  unfold rotatedGaussianPrefactor
  rw [exp_I_mul_add_pi, exp_two_I_mul_add_pi, neg_mul]

/-- Shifting `θ ↦ θ + π` negates `rotatedExpPolyGaussian` unconditionally (via `y ↦ -y`). -/
theorem rotatedExpPolyGaussian_add_pi {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    (g_s : ℂ) (θ : ℝ) :
    rotatedExpPolyGaussian s c b g_s (θ + Real.pi) = -rotatedExpPolyGaussian s c b g_s θ := by
  unfold rotatedExpPolyGaussian
  rw [exp_I_mul_add_pi, exp_two_I_mul_add_pi, neg_mul]
  refine congrArg (-(Complex.exp (Complex.I * (θ : ℂ)) * ·)) ?_
  rw [← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Complex.ofReal_neg, neg_sq, mul_neg, neg_mul, neg_neg]

/-- Continuity of `rotatedGaussianPrefactor g_s` on
`{θ : ℝ | exp (2 * I * θ) / g_s ∈ Complex.slitPlane}`. -/
theorem continuousOn_rotatedGaussianPrefactor (g_s : ℂ) :
    ContinuousOn (rotatedGaussianPrefactor g_s)
      {θ : ℝ | Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s ∈ Complex.slitPlane} := by
  intro θ hθ
  have h1 : ContinuousAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) θ :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
  have hden : ContinuousAt (fun t : ℝ => Complex.exp (2 * Complex.I * (t : ℂ)) / g_s) θ :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).div_const g_s).continuousAt
  have h2 : ContinuousAt
      (fun t : ℝ => (Real.pi : ℂ) / (Complex.exp (2 * Complex.I * (t : ℂ)) / g_s)) θ :=
    continuousAt_const.div hden (Complex.slitPlane_ne_zero hθ)
  have h3 : ContinuousAt
      (fun t : ℝ =>
        ((Real.pi : ℂ) / (Complex.exp (2 * Complex.I * (t : ℂ)) / g_s)) ^ (1 / 2 : ℂ)) θ :=
    h2.cpow continuousAt_const (ofReal_div_mem_slitPlane Real.pi_pos hθ)
  exact (h1.mul h3).continuousWithinAt

/-- **Single-integral contour-rotation invariance on connected components:** on any connected
subset `S` of `{θ : ℝ | exp (2 * I * θ) / g_s ∈ Complex.slitPlane}`, the prefactor
`rotatedGaussianPrefactor g_s θ` is constant. -/
theorem rotatedGaussianPrefactor_eq_on_isPreconnected {g_s : ℂ} {S : Set ℝ}
    (hS : IsPreconnected S)
    (hsub : S ⊆ {θ : ℝ | Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s ∈ Complex.slitPlane})
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ S) (h₂ : θ₂ ∈ S) :
    rotatedGaussianPrefactor g_s θ₁ = rotatedGaussianPrefactor g_s θ₂ := by
  have hg : g_s ≠ 0 := by
    intro h
    have := Complex.slitPlane_ne_zero (hsub h₁)
    simp [h] at this
  have hne : rotatedGaussianPrefactor g_s θ₁ ≠ 0 := rotatedGaussianPrefactor_ne_zero hg θ₁
  have heq := hS.eq_of_sq_eq ((continuousOn_rotatedGaussianPrefactor g_s).mono hsub)
    continuousOn_const
    (fun θ _ => by simp only [Pi.pow_apply, rotatedGaussianPrefactor_sq hg])
    (fun _ => hne) h₁ rfl
  exact (heq h₂).symm

/-- **Single-integral contour-rotation invariance on connected components** for
`rotatedExpPolyGaussian`. -/
theorem rotatedExpPolyGaussian_eq_on_isPreconnected {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    {g_s : ℂ} {S : Set ℝ} (hS : IsPreconnected S)
    (hsub : S ⊆ {θ : ℝ | 0 < (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s).re})
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ S) (h₂ : θ₂ ∈ S) :
    rotatedExpPolyGaussian s c b g_s θ₁ = rotatedExpPolyGaussian s c b g_s θ₂ := by
  rw [rotatedExpPolyGaussian_eq s c b (hsub h₁), rotatedExpPolyGaussian_eq s c b (hsub h₂),
    rotatedGaussianPrefactor_eq_on_isPreconnected hS (fun θ hθ => Or.inl (hsub hθ)) h₁ h₂]

/-- **Unconditional ratio invariance:** the ratio of two rotated exponential-polynomial Gaussian
integrals is independent of the admissible angle `θ`, even across connected components. -/
theorem rotatedExpPolyGaussian_div_eq {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (c₁ b₁ : ι₁ → ℂ)
    (s₂ : Finset ι₂) (c₂ b₂ : ι₂ → ℂ) {g_s : ℂ} {θ₁ θ₂ : ℝ}
    (hre₁ : 0 < (Complex.exp (2 * Complex.I * (θ₁ : ℂ)) / g_s).re)
    (hre₂ : 0 < (Complex.exp (2 * Complex.I * (θ₂ : ℂ)) / g_s).re) :
    rotatedExpPolyGaussian s₁ c₁ b₁ g_s θ₁ /
        rotatedExpPolyGaussian s₂ c₂ b₂ g_s θ₁ =
      rotatedExpPolyGaussian s₁ c₁ b₁ g_s θ₂ /
        rotatedExpPolyGaussian s₂ c₂ b₂ g_s θ₂ := by
  have hg : g_s ≠ 0 := by intro h; simp [h] at hre₁
  rw [rotatedExpPolyGaussian_eq s₁ c₁ b₁ hre₁,
    rotatedExpPolyGaussian_eq s₂ c₂ b₂ hre₁,
    rotatedExpPolyGaussian_eq s₁ c₁ b₁ hre₂,
    rotatedExpPolyGaussian_eq s₂ c₂ b₂ hre₂,
    mul_div_mul_left _ _ (rotatedGaussianPrefactor_ne_zero hg θ₁),
    mul_div_mul_left _ _ (rotatedGaussianPrefactor_ne_zero hg θ₂)]

/-- **Mirror quarter-turn symmetry:** replacing `(g_s, θ) ↦ (-g_s, θ + π/2)` preserves
`exp (2 * I * θ) / g_s` identically (and thus preserves `0 < re`). -/
theorem exp_two_I_mul_add_pi_div_two_div_neg (g_s : ℂ) (θ : ℝ) :
    Complex.exp (2 * Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ)) / (-g_s) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s := by
  push_cast
  rw [show 2 * Complex.I * ((θ : ℂ) + Real.pi / 2) =
        2 * Complex.I * θ + Real.pi * Complex.I by ring,
    Complex.exp_add_pi_mul_I, neg_div_neg_eq]

/-- Stokes-ray convergence check: for any `t > 0` and purely imaginary parameter `-t * i`, at
`θ = -π/4` we have `exp (2iθ) / (-t * i) = 1 / t`, which has strictly positive real part. -/
theorem re_exp_two_I_mul_neg_pi_div_four_div_neg_mul_I_pos {t : ℝ} (ht : 0 < t) :
    0 < (Complex.exp (2 * Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) /
      (-(t : ℂ) * Complex.I)).re := by
  have hexp : Complex.exp (2 * Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) = -Complex.I := by
    push_cast
    rw [show 2 * Complex.I * (-(Real.pi : ℂ) / 4) = -(Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_neg_pi_div_two_mul_I]
  rw [hexp]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hsimp : -Complex.I / (-(t : ℂ) * Complex.I) = ((t⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp [ht0, Complex.I_ne_zero]
  rw [hsimp, Complex.ofReal_re]
  positivity

end

end TauCeti
