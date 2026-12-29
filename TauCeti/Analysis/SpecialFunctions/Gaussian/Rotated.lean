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

/-!
# Complex Gaussian integrals on rotated rays

This file develops complex Gaussian integrals of finite exponential polynomials along rotated rays
`e^{iθ} ℝ`, building directly on Mathlib's `integrable_cexp_quadratic` and
`integral_cexp_quadratic` (corresponding to `§1.1` of `TauCetiRoadmap/ChernSimonsMatrixModels`).

## Main definitions and results

* `TauCeti.gaussianPrefactor_ne_zero`, `TauCeti.gaussianPrefactor_sq`, and
  `TauCeti.differentiableOn_gaussianEval`: nonvanishing, squaring, and holomorphicity of
  `(a, b) ↦ (π / a)^(1/2) * exp (b^2 / (4 * a))` on `Complex.slitPlane × ℂ`.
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
  (2012), 1873–1910 (`arXiv:1105.2012`), Section 4, equations (4.1)–(4.2) (whose integer-level
  value is `g_s = +2πi / (k + N)`, the negative of Conventions 2).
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
  rw [Complex.cpow_def_of_ne_zero hpi]
  exact Complex.exp_ne_zero _

/-- Squaring the Gaussian prefactor `(π / a)^(1/2)` yields `π / a` whenever `a ≠ 0`. -/
theorem gaussianPrefactor_sq {a : ℂ} (ha : a ≠ 0) :
    (((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ)) ^ 2 = (Real.pi : ℂ) / a := by
  have hpi : (Real.pi : ℂ) / a ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ha
  rw [sq, ← Complex.cpow_add _ _ hpi]
  norm_num

private lemma pi_div_mem_slitPlane {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    (Real.pi : ℂ) / a ∈ Complex.slitPlane := by
  have ha0 : a ≠ 0 := Complex.slitPlane_ne_zero ha
  have hnorm : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha0
  rw [div_eq_mul_inv, Complex.mem_slitPlane_iff]
  rcases Complex.mem_slitPlane_iff.mp ha with hre | him
  · left
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re]
    exact mul_pos Real.pi_pos (div_pos hre hnorm)
  · right
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
    exact mul_ne_zero Real.pi_ne_zero (div_ne_zero (neg_ne_zero.mpr him) hnorm.ne')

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
    hdiv.cpow_const (pi_div_mem_slitPlane hp)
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

/-- Integrability of `y ↦ exp (-a * y^2) * ∑ j ∈ s, c j * exp (b j * y)` for `0 < a.re`. -/
theorem integrable_cexp_neg_mul_sq_mul_sum {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    {a : ℂ} (ha : 0 < a.re) :
    Integrable (fun y : ℝ => Complex.exp (-a * (y : ℂ) ^ 2) *
      ∑ j ∈ s, c j * Complex.exp (b j * (y : ℂ))) volume := by
  have hrew : (fun y : ℝ => Complex.exp (-a * (y : ℂ) ^ 2) *
      ∑ j ∈ s, c j * Complex.exp (b j * (y : ℂ))) =
      fun y : ℝ => ∑ j ∈ s, c j * Complex.exp (-a * (y : ℂ) ^ 2 + b j * (y : ℂ) + 0) := by
    ext y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_zero, Complex.exp_add]
    ring
  rw [hrew]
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
  have hrew : (fun y : ℝ => Complex.exp (-a * (y : ℂ) ^ 2) *
      ∑ j ∈ s, c j * Complex.exp (b j * (y : ℂ))) =
      fun y : ℝ =>
        ∑ j ∈ s, c j * Complex.exp ((-a) * (y : ℂ) ^ 2 + b j * (y : ℂ) + 0) := by
    ext y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_zero, Complex.exp_add]
    ring
  have hneg : (-a).re < 0 := by simpa using ha
  rw [hrew, MeasureTheory.integral_finsetSum s fun j _ =>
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
  have hexp2 :
      (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hgne : g_s ≠ 0 := by intro h; simp [h] at hre
  rw [mul_pow, hexp2]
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
  rw [mul_pow, gaussianPrefactor_sq (div_ne_zero (Complex.exp_ne_zero _) hg)]
  have hexp2 :
      (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  rw [hexp2]
  field_simp [Complex.exp_ne_zero _, hg]

/-- Shifting `θ ↦ θ + π` negates `rotatedGaussianPrefactor`. -/
theorem rotatedGaussianPrefactor_add_pi (g_s : ℂ) (θ : ℝ) :
    rotatedGaussianPrefactor g_s (θ + Real.pi) = -rotatedGaussianPrefactor g_s θ := by
  unfold rotatedGaussianPrefactor
  have h1 : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
      mul_neg_one]
  have h2 : Complex.exp (2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    push_cast
    have : 2 * Complex.I * ((θ : ℂ) + (Real.pi : ℂ)) =
        2 * Complex.I * (θ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [h1, h2, neg_mul]

/-- Shifting `θ ↦ θ + π` negates `rotatedExpPolyGaussian` unconditionally (via `y ↦ -y`). -/
theorem rotatedExpPolyGaussian_add_pi {ι : Type*} (s : Finset ι) (c b : ι → ℂ)
    (g_s : ℂ) (θ : ℝ) :
    rotatedExpPolyGaussian s c b g_s (θ + Real.pi) = -rotatedExpPolyGaussian s c b g_s θ := by
  unfold rotatedExpPolyGaussian
  have h1 : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
      mul_neg_one]
  have h2 : Complex.exp (2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    push_cast
    have : 2 * Complex.I * ((θ : ℂ) + (Real.pi : ℂ)) =
        2 * Complex.I * (θ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [h1, h2, neg_mul]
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
    h2.cpow continuousAt_const (pi_div_mem_slitPlane hθ)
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
  have hcont : ContinuousOn
      (fun θ => rotatedGaussianPrefactor g_s θ / rotatedGaussianPrefactor g_s θ₁) S :=
    ((continuousOn_rotatedGaussianPrefactor g_s).mono hsub).div_const _
  set f : ℝ → ℂ :=
    fun θ => rotatedGaussianPrefactor g_s θ / rotatedGaussianPrefactor g_s θ₁
  have hsub12 : f '' S ⊆ ({(1 : ℂ)} : Set ℂ) ∪ {(-1 : ℂ)} := by
    rintro _ ⟨θ, _, rfl⟩
    have hsq : (f θ) ^ 2 = 1 := by
      rw [div_pow, rotatedGaussianPrefactor_sq hg θ, rotatedGaussianPrefactor_sq hg θ₁,
        div_self (by rw [← rotatedGaussianPrefactor_sq hg θ₁]; exact pow_ne_zero 2 hne)]
    exact sq_eq_one_iff.mp hsq
  have hcases := isPreconnected_iff_subset_of_disjoint_closed.mp (hS.image f hcont)
    {(1 : ℂ)} {(-1 : ℂ)} isClosed_singleton isClosed_singleton hsub12 (by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨_, hz1, hz2⟩
      have : (1 : ℂ) = -1 := hz1.symm.trans hz2
      norm_num at this)
  have hf1 : (1 : ℂ) ∈ f '' S := ⟨θ₁, h₁, div_self hne⟩
  have hsub_one : f '' S ⊆ {(1 : ℂ)} := hcases.resolve_right fun h => by
    have h1 : (1 : ℂ) = -1 := h hf1
    norm_num at h1
  exact ((div_eq_one_iff_eq hne).mp (hsub_one ⟨θ₂, h₂, rfl⟩)).symm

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
  have h : 2 * Complex.I * ((θ : ℂ) + (Real.pi : ℂ) / 2) =
      2 * Complex.I * (θ : ℂ) + (Real.pi : ℂ) * Complex.I := by ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, neg_div_neg_eq]

/-- Stokes-ray convergence check: for any `t > 0` and purely imaginary parameter `-t * i`, at
`θ = -π/4` we have `exp (2iθ) / (-t * i) = 1 / t`, which has strictly positive real part. -/
theorem re_exp_two_I_mul_neg_pi_div_four_div_neg_mul_I_pos {t : ℝ} (ht : 0 < t) :
    0 < (Complex.exp (2 * Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) /
      (-(t : ℂ) * Complex.I)).re := by
  have hexp : Complex.exp (2 * Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) = -Complex.I := by
    push_cast
    have h : 2 * Complex.I * (-(Real.pi : ℂ) / 4) = -((Real.pi : ℂ) / 2 * Complex.I) := by ring
    rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hexp]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hsimp : -Complex.I / (-(t : ℂ) * Complex.I) = ((t⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp [ht0, Complex.I_ne_zero]
  rw [hsimp, Complex.ofReal_re]
  positivity

end

end TauCeti
