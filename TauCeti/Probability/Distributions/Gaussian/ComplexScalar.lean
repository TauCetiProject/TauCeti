/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Centred complex Gaussians with a prescribed pseudo-variance

A centred complex random variable `w` with finite second moment has two second-order moments:
its variance `E |w|²` and its pseudo-variance `E w²`. The Cauchy–Schwarz inequality gives
`‖E w²‖ ≤ E |w|²`. This file constructs, for every `v ≥ 0` and `σ` with `‖σ‖ ≤ v`, a centred
Gaussian law on `ℂ` whose variance is `v` and whose pseudo-variance is `σ`. Write
`ω = exp (i arg σ / 2)`, so that `ω² ‖σ‖ = σ`. The law is that of `ω (x + y i)` for independent
real Gaussians `x` and `y` of variances `(v + ‖σ‖) / 2` and `(v - ‖σ‖) / 2`.

At `v = 1` and `σ = 0` it is the standard proper complex Gaussian
`TauCeti.Probability.properComplexGaussianScalar`. A general `σ` gives the Gaussian reference law
for the Lindeberg replacement of random matrices with i.i.d. entries whose pseudo-variance does
not vanish.

## Main results

* `complexGaussianScalar v σ`: the law of `ω (x + y i)` above, with `complexGaussianScalar_def`.
* `isGaussian_complexGaussianScalar`: it is a Gaussian measure on `ℂ`, regarded as a real
  vector space.
* `integral_id_complexGaussianScalar`: its mean is `0`.
* `integral_sq_complexGaussianScalar`: for `‖σ‖ ≤ v`, its pseudo-variance `E w²` is `σ`.
* `integral_norm_sq_complexGaussianScalar`: for `‖σ‖ ≤ v`, its variance `E |w|²` is `v`.
* `complexGaussianScalar_one_zero`: the parameters `v = 1`, `σ = 0` give the standard proper
  complex Gaussian.

## References

* B. Picinbono, *Second-order complex random vectors and normal distributions*, IEEE Trans.
  Signal Process. 44 (1996), 2637–2640.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- The centred Gaussian law on `ℂ` with variance `v` and pseudo-variance `σ`. It is the law of
`exp (i arg σ / 2) (x + y i)` for independent real Gaussians `x` and `y` of variances
`(v + ‖σ‖) / 2` and `(v - ‖σ‖) / 2`. The moments are `v` and `σ` only when `‖σ‖ ≤ v`; otherwise
the second variance is truncated to `0`. -/
def complexGaussianScalar (v : ℝ≥0) (σ : ℂ) : Measure ℂ :=
  ((gaussianReal 0 ((v + ‖σ‖) / 2).toNNReal).prod
      (gaussianReal 0 ((v - ‖σ‖) / 2).toNNReal)).map
    fun p ↦ exp ((arg σ / 2 : ℝ) * I) * (p.1 + p.2 * I)

/-- A complex Gaussian with prescribed pseudo-variance is the law of the rotated complex
combination of two independent centred real Gaussians. -/
theorem complexGaussianScalar_def (v : ℝ≥0) (σ : ℂ) :
    complexGaussianScalar v σ =
      ((gaussianReal 0 ((v + ‖σ‖) / 2).toNNReal).prod
          (gaussianReal 0 ((v - ‖σ‖) / 2).toNNReal)).map
        fun p ↦ exp ((arg σ / 2 : ℝ) * I) * (p.1 + p.2 * I) :=
  (rfl)

/-- The defining map is the real-linear map `p ↦ ω (p.1 + p.2 i)`. -/
private theorem complexGaussianScalar_eq_map_clm (v : ℝ≥0) (σ : ℂ) :
    complexGaussianScalar v σ =
      ((gaussianReal 0 ((v + ‖σ‖) / 2).toNNReal).prod
          (gaussianReal 0 ((v - ‖σ‖) / 2).toNNReal)).map
        ⇑(exp ((arg σ / 2 : ℝ) * I) • (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) := by
  rw [complexGaussianScalar_def]
  congr 1
  ext p
  simp [equivRealProdCLM_symm_apply]

/-- A complex Gaussian with prescribed pseudo-variance is a Gaussian measure on `ℂ`, regarded as
a real vector space. -/
instance isGaussian_complexGaussianScalar (v : ℝ≥0) (σ : ℂ) :
    IsGaussian (complexGaussianScalar v σ) := by
  rw [complexGaussianScalar_eq_map_clm]
  infer_instance

/-- The second moment of a complex Gaussian with prescribed pseudo-variance is finite. -/
theorem integrable_norm_sq_complexGaussianScalar (v : ℝ≥0) (σ : ℂ) :
    Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) (complexGaussianScalar v σ) :=
  (IsGaussian.memLp_id (complexGaussianScalar v σ) 2 (by simp)).integrable_norm_pow (by simp)

/-- The first and second moments of the real coordinates under a product of centred real
Gaussians. -/
private theorem integral_prod_gaussianReal (a b : ℝ≥0) :
    let γ := (gaussianReal 0 a).prod (gaussianReal 0 b)
    (∫ p, p.1 ∂γ) = 0 ∧ (∫ p, p.2 ∂γ) = 0 ∧ (∫ p, p.1 ^ 2 ∂γ) = a ∧
      (∫ p, p.2 ^ 2 ∂γ) = b ∧ ∫ p, p.1 * p.2 ∂γ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [integral_fun_fst (f := fun x : ℝ ↦ x)]
  · simp [integral_fun_snd (f := fun x : ℝ ↦ x)]
  · simp [integral_fun_fst (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  · simp [integral_fun_snd (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  · simp [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]

/-- Integrability of the real coordinates and their squares under a product of real
Gaussians. -/
private theorem integrable_prod_gaussianReal (a b : ℝ≥0) :
    let γ := (gaussianReal 0 a).prod (gaussianReal 0 b)
    Integrable (fun p : ℝ × ℝ ↦ p.1) γ ∧ Integrable (fun p : ℝ × ℝ ↦ p.2) γ ∧
      Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) γ ∧ Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) γ ∧
      Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) γ := by
  have h1 (c : ℝ≥0) : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 c) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2 (c : ℝ≥0) : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 c) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact ⟨(h1 a).comp_fst _, (h1 b).comp_snd _, (h2 a).comp_fst _, (h2 b).comp_snd _,
    (h1 a).mul_prod (h1 b)⟩

/-- For `‖σ‖ ≤ v`, neither coordinate variance in `complexGaussianScalar v σ` is truncated. -/
private theorem coe_toNNReal_variances_of_norm_le {v : ℝ≥0} {σ : ℂ} (hσ : ‖σ‖ ≤ v) :
    (((v + ‖σ‖) / 2).toNNReal : ℝ) = (v + ‖σ‖) / 2 ∧
      (((v - ‖σ‖) / 2).toNNReal : ℝ) = (v - ‖σ‖) / 2 :=
  ⟨Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by linarith)⟩

/-- The integral of `f + g i` for integrable real functions `f` and `g` is
`∫ f + (∫ g) i`. -/
private theorem integral_ofReal_add_ofReal_mul_I {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, ((f x : ℂ) + (g x : ℂ) * I) ∂μ = (∫ x, f x ∂μ : ℝ) + (∫ x, g x ∂μ : ℝ) * I := by
  have hf' : Integrable (fun x ↦ (f x : ℂ)) μ := hf.ofReal
  have hg' : Integrable (fun x ↦ (g x : ℂ) * I) μ := hg.ofReal.mul_const I
  rw [integral_add hf' hg']
  simp [integral_mul_const, integral_complex_ofReal]

/-- A complex Gaussian with prescribed pseudo-variance is centred. -/
@[simp]
theorem integral_id_complexGaussianScalar (v : ℝ≥0) (σ : ℂ) :
    ∫ w, w ∂complexGaussianScalar v σ = 0 := by
  obtain ⟨h₁, h₂, -, -, -⟩ := integral_prod_gaussianReal ((v + ‖σ‖) / 2).toNNReal
    ((v - ‖σ‖) / 2).toNNReal
  obtain ⟨i₁, i₂, -, -, -⟩ := integrable_prod_gaussianReal ((v + ‖σ‖) / 2).toNNReal
    ((v - ‖σ‖) / 2).toNNReal
  rw [complexGaussianScalar_def, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_ofReal_add_ofReal_mul_I i₁ i₂]
  simp [h₁, h₂]

/-- For `‖σ‖ ≤ v`, the pseudo-variance `E w²` of `complexGaussianScalar v σ` is `σ`. -/
theorem integral_sq_complexGaussianScalar {v : ℝ≥0} {σ : ℂ} (hσ : ‖σ‖ ≤ v) :
    ∫ w, w ^ 2 ∂complexGaussianScalar v σ = σ := by
  obtain ⟨ha, hb⟩ := coe_toNNReal_variances_of_norm_le hσ
  set a := ((v + ‖σ‖) / 2).toNNReal
  set b := ((v - ‖σ‖) / 2).toNNReal
  obtain ⟨-, -, h₁₁, h₂₂, h₁₂⟩ := integral_prod_gaussianReal a b
  obtain ⟨-, -, i₁₁, i₂₂, i₁₂⟩ := integrable_prod_gaussianReal a b
  have hab : (a : ℝ) - b = ‖σ‖ := by
    rw [ha, hb]
    ring
  have hω : exp ((arg σ / 2 : ℝ) * I) ^ 2 * ‖σ‖ = σ := by
    have h2 : ((2 : ℕ) : ℂ) * ((arg σ / 2 : ℝ) * I) = arg σ * I := by
      push_cast
      ring
    rw [← exp_natCast_mul, h2, mul_comm, norm_mul_exp_arg_mul_I]
  have hpt (p : ℝ × ℝ) : (exp ((arg σ / 2 : ℝ) * I) * (p.1 + p.2 * I)) ^ 2 =
      exp ((arg σ / 2 : ℝ) * I) ^ 2 *
        (((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) + ((2 * (p.1 * p.2) : ℝ) : ℂ) * I) := by
    generalize exp ((arg σ / 2 : ℝ) * I) = ω
    push_cast
    linear_combination ω ^ 2 * (p.2 : ℂ) ^ 2 * I_sq
  rw [complexGaussianScalar_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hpt]
  rw [integral_const_mul, integral_ofReal_add_ofReal_mul_I (i₁₁.sub' i₂₂) (i₁₂.const_mul 2),
    integral_sub i₁₁ i₂₂]
  simpa [integral_const_mul, h₁₁, h₂₂, h₁₂, hab] using hω

/-- For `‖σ‖ ≤ v`, the variance `E |w|²` of `complexGaussianScalar v σ` is `v`. -/
theorem integral_norm_sq_complexGaussianScalar {v : ℝ≥0} {σ : ℂ} (hσ : ‖σ‖ ≤ v) :
    ∫ w, ‖w‖ ^ 2 ∂complexGaussianScalar v σ = v := by
  obtain ⟨ha, hb⟩ := coe_toNNReal_variances_of_norm_le hσ
  set a := ((v + ‖σ‖) / 2).toNNReal
  set b := ((v - ‖σ‖) / 2).toNNReal
  obtain ⟨-, -, h₁₁, h₂₂, -⟩ := integral_prod_gaussianReal a b
  obtain ⟨-, -, i₁₁, i₂₂, -⟩ := integrable_prod_gaussianReal a b
  have hpt (p : ℝ × ℝ) :
      ‖exp ((arg σ / 2 : ℝ) * I) * (p.1 + p.2 * I)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, ← normSq_eq_norm_sq, normSq_add_mul_I]
  rw [complexGaussianScalar_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hpt]
  rw [integral_add i₁₁ i₂₂]
  linarith

/-- The complex Gaussian with variance `1` and pseudo-variance `0` is the standard proper complex
Gaussian. -/
@[simp]
theorem complexGaussianScalar_one_zero :
    complexGaussianScalar 1 0 = properComplexGaussianScalar := by
  have h : properComplexGaussianScalar =
      (properComplexGaussianScalar.map fun z ↦ (z.re, z.im)).map
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, re_add_im]
  have hhalf : ((1 / 2 : ℝ)).toNNReal = 1 / 2 := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by norm_num)]
    norm_num
  rw [h, map_re_im_properComplexGaussianScalar, complexGaussianScalar_def]
  norm_num [hhalf]

end TauCeti.Probability
