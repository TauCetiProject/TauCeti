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
`integral_cexp_quadratic`. For any coupling `g_s : ℂ` and angle `θ : ℝ` with
`0 < (e^{2iθ} / g_s).re`, a rotated integral factors as the `θ`-dependent prefactor
`e^{iθ} (π / (e^{2iθ} / g_s))^(1/2)` times a `θ`-independent finite exponential sum. As a
consequence, the prefactor is constant on each connected component of the slit-plane domain,
single integrals are invariant on connected subsets of the convergence domain
`{θ : ℝ | 0 < (e^{2iθ} / g_s).re}` and negate unconditionally under `θ ↦ θ + π`, and the common
prefactor cancels unconditionally in normalized ratios of two rotated integrals across all
admissible angles (including across distinct connected components).

## Main definitions and results

* `Ne.gaussianPrefactor_ne_zero`: nonvanishing of the complex Gaussian prefactor `(π / a)^(1/2)`
  whenever `a ≠ 0`.
* `TauCeti.differentiableOn_gaussianEval`: holomorphicity of the Gaussian evaluator
  `(a, b) ↦ (π / a)^(1/2) * exp (b^2 / (4 * a))` on `Complex.slitPlane × ℂ`.
* `Finset.integrable_cexp_neg_mul_sq_mul_sum` and `Finset.integral_cexp_neg_mul_sq_mul_sum`:
  integrability and evaluation of complex Gaussian integrals against finite exponential
  polynomials.
* `Finset.rotatedExpPolyGaussian` and `Finset.rotatedExpPolyGaussian_def`: the rotated-ray
  Gaussian integral
  `e^{iθ} ∫_ℝ exp (-(e^{2iθ} / g_s) y^2) ∑ j ∈ s, c j * exp (b j * e^{iθ} y) dy`.
* `Complex.rotatedGaussianPrefactor`, `Complex.rotatedGaussianPrefactor_def`, and
  `Complex.rotatedGaussianPrefactor_sq`: the `θ`-dependent rotated Gaussian prefactor and its
  unconditional square identity `(g_s.rotatedGaussianPrefactor θ)^2 = π * g_s`.
* `IsPreconnected.rotatedGaussianPrefactor_eq_on_isPreconnected`: constancy of the rotated
  Gaussian prefactor on connected subsets of `{θ : ℝ | e^{2iθ} / g_s ∈ Complex.slitPlane}`.
* `Finset.rotatedExpPolyGaussian_eq_on_isPreconnected`: invariance of a single rotated integral on
  any connected subset of `{θ : ℝ | 0 < (e^{2iθ} / g_s).re}`.
* `Finset.rotatedExpPolyGaussian_add_pi`: shifting `θ ↦ θ + π` negates the rotated integral
  unconditionally.
* `Finset.rotatedExpPolyGaussian_div_eq`: unconditional independence of ratios of two rotated
  exponential-polynomial Gaussian integrals from the admissible angle `θ`.
* `Complex.exp_two_I_mul_add_pi_div_two_div_neg`: mirror quarter-turn invariance of
  `exp (2 * I * θ) / g_s` under `(g_s, θ) ↦ (-g_s, θ + π/2)`.
* `LT.lt.re_exp_two_I_mul_neg_pi_div_four_div_neg_mul_I_pos`: strict positivity of
  `(exp (2 * I * (-π/4)) / (-t * I)).re` for every `t > 0`.

## References

* A. Brini, B. Eynard, M. Mariño, *Torus knots and mirror symmetry*, Ann. Henri Poincaré 13
  (2012), 1873–1910 (`arXiv:1105.2012`), Section 4, equations (4.1)–(4.2) (which uses the integer-
  level sign convention `g_s = +2πi / (k + N)`, opposite in sign to `g_s = -2πi / (k + N)`).
-/

public section

noncomputable section

open MeasureTheory Complex Finset

/-! ### Prefactor properties and holomorphicity -/

namespace Ne

/-- The Gaussian prefactor `(π / a)^(1/2)` is nonzero whenever `a ≠ 0`. -/
theorem gaussianPrefactor_ne_zero {a : ℂ} (ha : a ≠ 0) :
    ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hpi : (Real.pi : ℂ) / a ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ha
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)

end Ne

namespace TauCeti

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
    hdiv.cpow_const (TauCeti.ofReal_div_mem_slitPlane Real.pi_pos hp)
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

/-- Public defining equation of `Finset.rotatedExpPolyGaussian`. -/
theorem rotatedExpPolyGaussian_def {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    (g_s : ℂ) (θ : ℝ) :
    s.rotatedExpPolyGaussian c b g_s θ =
      Complex.exp (Complex.I * (θ : ℂ)) *
        ∫ y : ℝ, Complex.exp (-(Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s) * (y : ℂ) ^ 2) *
          ∑ j ∈ s, c j * Complex.exp (b j * (Complex.exp (Complex.I * (θ : ℂ)) * (y : ℂ))) :=
  (rfl)

end Finset

namespace Complex

/-- The `θ`-dependent rotated Gaussian prefactor `e^{iθ} (π / (e^{2iθ} / g_s))^(1/2)`. -/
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
for every complex coupling `g_s`. -/
@[simp]
theorem rotatedGaussianPrefactor_sq (g_s : ℂ) (θ : ℝ) :
    (g_s.rotatedGaussianPrefactor θ) ^ 2 = (Real.pi : ℂ) * g_s := by
  rw [rotatedGaussianPrefactor_def, mul_pow, one_div, Complex.cpow_ofNat_inv_pow,
    mul_assoc (2 : ℂ), Complex.exp_ofNat_mul, div_div_eq_mul_div, mul_comm,
    div_mul_cancel₀ _ (pow_ne_zero 2 (Complex.exp_ne_zero _))]

/-- Shifting `θ ↦ θ + π` negates `Complex.rotatedGaussianPrefactor`. -/
@[simp]
theorem rotatedGaussianPrefactor_add_pi (g_s : ℂ) (θ : ℝ) :
    g_s.rotatedGaussianPrefactor (θ + Real.pi) = -g_s.rotatedGaussianPrefactor θ := by
  rw [rotatedGaussianPrefactor_def, rotatedGaussianPrefactor_def]
  push_cast
  rw [Complex.exp_I_mul_add_pi, Complex.exp_two_I_mul_add_pi, neg_mul]

/-- Continuity of `g_s.rotatedGaussianPrefactor` on
`{θ : ℝ | exp (2 * I * θ) / g_s ∈ Complex.slitPlane}`. -/
theorem continuousOn_rotatedGaussianPrefactor (g_s : ℂ) :
    ContinuousOn g_s.rotatedGaussianPrefactor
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
    h2.cpow continuousAt_const (TauCeti.ofReal_div_mem_slitPlane Real.pi_pos hθ)
  exact (h1.mul h3).continuousWithinAt

/-- **Mirror quarter-turn symmetry:** replacing `(g_s, θ) ↦ (-g_s, θ + π/2)` preserves
`exp (2 * I * θ) / g_s` identically (and thus preserves `0 < re`). -/
theorem exp_two_I_mul_add_pi_div_two_div_neg (g_s : ℂ) (θ : ℝ) :
    Complex.exp (2 * Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ)) / (-g_s) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s := by
  push_cast
  rw [show 2 * Complex.I * ((θ : ℂ) + Real.pi / 2) =
        2 * Complex.I * θ + Real.pi * Complex.I by ring,
    Complex.exp_add_pi_mul_I, neg_div_neg_eq]

end Complex

namespace Ne

/-- The rotated Gaussian prefactor is nonzero whenever `g_s ≠ 0`. -/
theorem rotatedGaussianPrefactor_ne_zero {g_s : ℂ} (hg : g_s ≠ 0) (θ : ℝ) :
    g_s.rotatedGaussianPrefactor θ ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _)
    ((div_ne_zero (Complex.exp_ne_zero _) hg).gaussianPrefactor_ne_zero)

end Ne

namespace IsPreconnected

/-- **Prefactor constancy on connected subsets of the slit-plane domain:** on any preconnected
subset `S` of `{θ : ℝ | exp (2 * I * θ) / g_s ∈ Complex.slitPlane}`, the prefactor
`g_s.rotatedGaussianPrefactor θ` is constant. -/
theorem rotatedGaussianPrefactor_eq_on_isPreconnected {g_s : ℂ} {S : Set ℝ}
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
`∑ j ∈ s, c j * exp (b j ^ 2 * g_s / 4)`. -/
theorem rotatedExpPolyGaussian_eq {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    {g_s : ℂ} {θ : ℝ} (hre : 0 < (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s).re) :
    s.rotatedExpPolyGaussian c b g_s θ =
      g_s.rotatedGaussianPrefactor θ * ∑ j ∈ s, c j * Complex.exp (b j ^ 2 * g_s / 4) := by
  rw [rotatedExpPolyGaussian_def, Complex.rotatedGaussianPrefactor_def]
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
    s.integral_cexp_neg_mul_sq_mul_sum c (fun j => b j * Complex.exp (Complex.I * (θ : ℂ))) hre,
    ← mul_assoc]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (c j * Complex.exp ·) ?_
  have hgne : g_s ≠ 0 := by intro h; simp [h] at hre
  rw [mul_pow, mul_assoc (2 : ℂ), Complex.exp_ofNat_mul]
  field_simp [Complex.exp_ne_zero _, hgne]

/-- Shifting `θ ↦ θ + π` negates `Finset.rotatedExpPolyGaussian` unconditionally
(via `y ↦ -y`). -/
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

/-- **Single-integral contour-rotation invariance on connected components:** on any preconnected
subset `S` of the convergence domain `{θ : ℝ | 0 < (exp (2 * I * θ) / g_s).re}`, the rotated
integral `s.rotatedExpPolyGaussian c b g_s θ` is constant. -/
theorem rotatedExpPolyGaussian_eq_on_isPreconnected {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    {g_s : ℂ} {S : Set ℝ} (hS : IsPreconnected S)
    (hsub : S ⊆ {θ : ℝ | 0 < (Complex.exp (2 * Complex.I * (θ : ℂ)) / g_s).re})
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ S) (h₂ : θ₂ ∈ S) :
    s.rotatedExpPolyGaussian c b g_s θ₁ = s.rotatedExpPolyGaussian c b g_s θ₂ := by
  rw [s.rotatedExpPolyGaussian_eq c b (hsub h₁), s.rotatedExpPolyGaussian_eq c b (hsub h₂),
    hS.rotatedGaussianPrefactor_eq_on_isPreconnected
      (fun θ hθ => Complex.mem_slitPlane_iff.mpr (Or.inl (hsub hθ))) h₁ h₂]

/-- **Unconditional ratio invariance:** the ratio of two rotated exponential-polynomial Gaussian
integrals is independent of the admissible angle `θ`, even across connected components. -/
theorem rotatedExpPolyGaussian_div_eq {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (c₁ b₁ : ι₁ → ℂ)
    (s₂ : Finset ι₂) (c₂ b₂ : ι₂ → ℂ) {g_s : ℂ} {θ₁ θ₂ : ℝ}
    (hre₁ : 0 < (Complex.exp (2 * Complex.I * (θ₁ : ℂ)) / g_s).re)
    (hre₂ : 0 < (Complex.exp (2 * Complex.I * (θ₂ : ℂ)) / g_s).re) :
    s₁.rotatedExpPolyGaussian c₁ b₁ g_s θ₁ /
        s₂.rotatedExpPolyGaussian c₂ b₂ g_s θ₁ =
      s₁.rotatedExpPolyGaussian c₁ b₁ g_s θ₂ /
        s₂.rotatedExpPolyGaussian c₂ b₂ g_s θ₂ := by
  have hg : g_s ≠ 0 := by intro h; simp [h] at hre₁
  rw [s₁.rotatedExpPolyGaussian_eq c₁ b₁ hre₁,
    s₂.rotatedExpPolyGaussian_eq c₂ b₂ hre₁,
    s₁.rotatedExpPolyGaussian_eq c₁ b₁ hre₂,
    s₂.rotatedExpPolyGaussian_eq c₂ b₂ hre₂,
    mul_div_mul_left _ _ (hg.rotatedGaussianPrefactor_ne_zero θ₁),
    mul_div_mul_left _ _ (hg.rotatedGaussianPrefactor_ne_zero θ₂)]

end Finset

namespace LT.lt

/-- Stokes-ray convergence check: for any `t > 0`, the real part of
`exp (2 * I * (-π / 4)) / (-t * I)` is strictly positive (via the intermediate calculation
`exp (2 * I * (-π / 4)) / (-t * I) = (t⁻¹ : ℝ)`). -/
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

end LT.lt

end
