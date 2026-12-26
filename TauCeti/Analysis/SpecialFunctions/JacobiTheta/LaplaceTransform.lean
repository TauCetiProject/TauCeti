/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.LaplaceTransform.HalfPowerGaussian
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Laplace transforms of the theta functions

For `Re s > 0`, real `ℓ` and complex `β` with `|Re β| + |Im β| ≤ ℓ`, and with the principal
square root `√s`, the theta functions with lattice parameter `τ = iπt/ℓ²` have the Laplace
transforms (DLMF 20.10.4–20.10.5)

  `∫₀^∞ e^{-st} θ₁(βπ/(2ℓ)|iπt/ℓ²) dt = -∫₀^∞ e^{-st} θ₂((ℓ + β)π/(2ℓ)|iπt/ℓ²) dt`
    `= (ℓ/√s) sinh(β√s) / cosh(ℓ√s)`,
  `∫₀^∞ e^{-st} θ₃((ℓ + β)π/(2ℓ)|iπt/ℓ²) dt = ∫₀^∞ e^{-st} θ₄(βπ/(2ℓ)|iπt/ℓ²) dt`
    `= (ℓ/√s) cosh(β√s) / sinh(ℓ√s)`,

with absolutely convergent integrals. The condition on `β` forces `ℓ ≥ 0`; at `ℓ = 0` it forces
`β = 0` and the lattice parameter is `0`, where the theta functions take the junk value `0`, so
that all four integrands and right-hand sides are `0`.

For `ℓ > 0` the inversion `τ ↦ -1/τ` writes `θ₁` and `θ₄` at time `t` as alternating and plain
sums of the image Gaussians `(ℓ/√(πt)) e^{-((2n+1)ℓ ± β)²/(4t)}`. Each image has an elementary
Laplace transform, `TauCeti.hasLaplace_cpow_neg_half_mul_cexp`; the condition on `β` makes the
absolute integrals of the images summable, so the series may be integrated term by term, and the
resulting geometric series sum to the hyperbolic quotients.

## Main results

* `TauCeti.integral_exp_mul_jacobiThetaOne`, `TauCeti.integral_exp_mul_jacobiThetaTwo`:
  DLMF 20.10.4.
* `TauCeti.integral_exp_mul_jacobiThetaThree`, `TauCeti.integral_exp_mul_jacobiThetaFour`:
  DLMF 20.10.5.

## References

* NIST *Digital Library of Mathematical Functions*, 20.10.4–20.10.5,
  <https://dlmf.nist.gov/20.10>.
* Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
  `DLMF/Theta/LaplaceTransforms.lean` (`laplace_jacobiThetaOneTau`,
  `laplace_jacobiThetaThreeTau`), whose proof is followed; the transform of a single image there
  is computed from an integral representation of the Macdonald function and is replaced here by
  `TauCeti.hasLaplace_cpow_neg_half_mul_cexp`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real

namespace TauCeti

/-! ### The image Gaussians -/

/-- The image Gaussian `(πt)^{-1/2} e^{-a²/(4t)}` at displacement `a`. -/
private def gaussImage (a : ℂ) (t : ℝ) : ℂ :=
  ((π * t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (-a ^ 2 / (4 * t))

/-- The image Gaussian depends on the displacement only through its square. -/
private lemma gaussImage_neg (a : ℂ) (t : ℝ) : gaussImage (-a) t = gaussImage a t := by
  simp only [gaussImage, neg_sq]

/-- The Laplace transform of one image Gaussian. -/
private lemma hasLaplace_gaussImage {a s : ℂ} (ha : 0 ≤ (a ^ 2).re) (ha' : 0 ≤ a.re)
    (hs : 0 < s.re) :
    HasLaplace (gaussImage a) s (cexp (-(a * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ)) := by
  unfold gaussImage
  exact hasLaplace_cpow_neg_half_mul_cexp ha ha' hs

/-- The real function that bounds the norm of the Laplace integrand of an image Gaussian. -/
private lemma norm_cexp_mul_gaussImage_le {s a : ℂ} {b t : ℝ} (ht : 0 < t)
    (hb : b ^ 2 ≤ (a ^ 2).re) :
    ‖cexp (-s * t) * gaussImage a t‖ ≤
      Real.exp (-(s.re * t)) * (π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-b ^ 2 / (4 * t)) := by
  have h4t : (4 * t : ℂ) = ((4 * t : ℝ) : ℂ) := by push_cast; ring
  rw [gaussImage, ← mul_assoc, norm_mul, norm_mul, norm_exp, norm_exp,
    norm_cpow_eq_rpow_re_of_pos (by positivity), h4t, div_ofReal_re]
  have h1 : (-s * t).re = -(s.re * t) := by simp
  have h2 : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
  rw [h1, h2, neg_re]
  gcongr

/-! ### The images of the theta functions -/

/-- The pair of image Gaussians at displacements `(2n+1)ℓ ∓ β`, weighted by `cⁿ` and `cⁿ⁺¹`. -/
private def imagePair (c β : ℂ) (ℓ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  c ^ n * (gaussImage ((2 * n + 1) * ℓ - β) t + c * gaussImage ((2 * n + 1) * ℓ + β) t)

/-- The exponents after the inversion `τ ↦ -1/τ` at `τ = iπt/ℓ²` complete to a square. -/
private lemma exponent_eq {ℓ : ℝ} (hℓ : ℓ ≠ 0) (t : ℝ) (β : ℂ) (n : ℤ) :
    I * (-1 / (I * π * t / ℓ ^ 2)) * (β * π / (2 * ℓ)) ^ 2 / π +
        π * I * (-1 / (I * π * t / ℓ ^ 2)) * (n + 1 / 2) ^ 2 +
        (2 * n + 1) * I * (β * π / (2 * ℓ) * (-1 / (I * π * t / ℓ ^ 2))) =
      -((2 * n + 1) * ℓ + β) ^ 2 / (4 * t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  field_simp
  ring

/-- The lattice parameter `τ = iπt/ℓ²` is nonzero for `ℓ ≠ 0` and `t ≠ 0`. -/
private lemma I_mul_pi_mul_div_ne_zero {ℓ t : ℝ} (hℓ : ℓ ≠ 0) (ht : t ≠ 0) :
    (I * π * t / ℓ ^ 2 : ℂ) ≠ 0 := by
  have := ofReal_ne_zero.2 hℓ
  have := ofReal_ne_zero.2 ht
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  simp_all

/-- The inverted lattice parameter at positive time lies in the upper half-plane. -/
private lemma im_neg_one_div_I_mul_pi_mul_pos {ℓ t : ℝ} (hℓ : ℓ ≠ 0) (ht : 0 < t) :
    0 < (-1 / (I * π * t / ℓ ^ 2)).im := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h : -1 / (I * π * t / ℓ ^ 2) = I * ((ℓ ^ 2 / (π * t) : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination -I_sq
  rw [h, I_mul_im, ofReal_re]
  positivity

/-- The reciprocal of the factor `(-iτ)^{1/2}` of the inversion at `τ = iπt/ℓ²` is
`ℓ (πt)^{-1/2}`. -/
private lemma inv_neg_I_mul_cpow_half {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (t : ℝ) :
    ((-I * (I * π * t / ℓ ^ 2)) ^ (1 / 2 : ℂ))⁻¹ = ℓ * ((π * t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have h : -I * (I * π * t / ℓ ^ 2) = ((ℓ⁻¹ ^ 2 : ℝ) : ℂ) * ((π * t : ℝ) : ℂ) := by
    push_cast
    linear_combination -(π * t / ℓ ^ 2 : ℂ) * I_sq
  rw [h, ofReal_mul_cpow (by positivity), ← ofReal_sqrt_eq_cpow (by positivity),
    Real.sqrt_sq (inv_nonneg.2 hℓ), cpow_neg, mul_inv, ofReal_inv, inv_inv]

/-- One term of the inverted theta series at `τ = iπt/ℓ²` is an image Gaussian. -/
private lemma inv_cpow_mul_cexp_mul_term {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (t : ℝ) (β : ℂ) (n : ℤ) :
    ((-I * (I * π * t / ℓ ^ 2)) ^ (1 / 2 : ℂ))⁻¹ *
        cexp (I * (-1 / (I * π * t / ℓ ^ 2)) * (β * π / (2 * ℓ)) ^ 2 / π) *
        (cexp (π * I * (-1 / (I * π * t / ℓ ^ 2)) * (n + 1 / 2) ^ 2) *
          cexp ((2 * n + 1) * I * (β * π / (2 * ℓ) * (-1 / (I * π * t / ℓ ^ 2))))) =
      ℓ * gaussImage ((2 * n + 1) * ℓ + β) t := by
  rcases hℓ.eq_or_lt with rfl | hℓ
  · simp
  rw [inv_neg_I_mul_cpow_half hℓ.le, mul_assoc, ← exp_add, ← exp_add, ← add_assoc,
    exponent_eq hℓ.ne', gaussImage, mul_assoc]

/-- At positive time `θ₄(βπ/(2ℓ)|iπt/ℓ²)` is the sum of the images at displacements
`(2n+1)ℓ + β`, `n ∈ ℤ`. -/
private lemma hasSum_int_jacobiThetaFour_image {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (β : ℂ) :
    HasSum (fun n : ℤ ↦ ℓ * gaussImage ((2 * n + 1) * ℓ + β) t)
      (jacobiThetaFour (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2)) := by
  have h := (hasSum_int_jacobiThetaTwo (β * π / (2 * ℓ) * (-1 / (I * π * t / ℓ ^ 2)))
    (im_neg_one_div_I_mul_pi_mul_pos hℓ.ne' ht)).mul_left
    (((-I * (I * π * t / ℓ ^ 2)) ^ (1 / 2 : ℂ))⁻¹ *
      cexp (I * (-1 / (I * π * t / ℓ ^ 2)) * (β * π / (2 * ℓ)) ^ 2 / π))
  rw [mul_assoc _ (cexp _) (jacobiThetaTwo _ _), ← jacobiThetaFour_neg_inv,
    inv_mul_cancel_left₀
      (neg_I_mul_cpow_half_ne_zero (I_mul_pi_mul_div_ne_zero hℓ.ne' ht.ne'))] at h
  exact h.congr_fun fun n ↦ (inv_cpow_mul_cexp_mul_term hℓ.le t β n).symm

/-- At positive time `θ₁(βπ/(2ℓ)|iπt/ℓ²)` is the alternating sum of the images at displacements
`(2n+1)ℓ + β`, `n ∈ ℤ`, with the sign `-(-1)ⁿ`. -/
private lemma hasSum_int_jacobiThetaOne_image {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (β : ℂ) :
    HasSum (fun n : ℤ ↦ -((-1) ^ n * (ℓ * gaussImage ((2 * n + 1) * ℓ + β) t)))
      (jacobiThetaOne (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2)) := by
  have h := (hasSum_int_jacobiThetaOne (β * π / (2 * ℓ) * (-1 / (I * π * t / ℓ ^ 2)))
    (im_neg_one_div_I_mul_pi_mul_pos hℓ.ne' ht)).mul_left
    (-(((-I * (I * π * t / ℓ ^ 2)) ^ (1 / 2 : ℂ))⁻¹ *
      cexp (I * (-1 / (I * π * t / ℓ ^ 2)) * (β * π / (2 * ℓ)) ^ 2 / π)))
  convert h using 1
  · funext n
    rw [← inv_cpow_mul_cexp_mul_term hℓ.le t β n]
    ring
  · rw [← inv_mul_cancel_left₀ (neg_I_mul_cpow_half_ne_zero
      (I_mul_pi_mul_div_ne_zero hℓ.ne' ht.ne')) (jacobiThetaOne _ _), jacobiThetaOne_neg_inv]
    ring

/-- The displacement `(2n+1)ℓ + β` at the index `-(n+1)` is `-((2n+1)ℓ - β)`. -/
private lemma displacement_neg_succ (n : ℕ) (ℓ : ℝ) (β : ℂ) :
    (2 * (((-((n : ℤ) + 1)) : ℤ) : ℂ) + 1) * ℓ + β = -((2 * n + 1) * ℓ - β) := by
  push_cast
  ring

/-- At positive time `θ₄(βπ/(2ℓ)|iπt/ℓ²)` is the sum of the image pairs with weight `1`. -/
private lemma hasSum_jacobiThetaFour_imagePair {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (β : ℂ) :
    HasSum (fun n : ℕ ↦ ℓ * imagePair 1 β ℓ n t)
      (jacobiThetaFour (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2)) := by
  refine (hasSum_int_jacobiThetaFour_image hℓ ht β).nat_add_neg_add_one.congr_fun fun n ↦ ?_
  rw [displacement_neg_succ, gaussImage_neg, Int.cast_natCast, imagePair]
  ring

/-- At positive time `θ₁(βπ/(2ℓ)|iπt/ℓ²)` is the sum of the image pairs with weight `-1`. -/
private lemma hasSum_jacobiThetaOne_imagePair {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (β : ℂ) :
    HasSum (fun n : ℕ ↦ ℓ * imagePair (-1) β ℓ n t)
      (jacobiThetaOne (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2)) := by
  refine (hasSum_int_jacobiThetaOne_image hℓ ht β).nat_add_neg_add_one.congr_fun fun n ↦ ?_
  rw [displacement_neg_succ, gaussImage_neg, Int.cast_natCast, imagePair, zpow_neg,
    zpow_add_one₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast, mul_neg_one, inv_neg, ← inv_pow,
    inv_neg_one]
  ring

/-! ### Term-by-term integration -/

/-- For `|Re β| + |Im β| ≤ ℓ` the displacement `(2n+1)ℓ + β` has nonnegative real part, and the
real part of its square is at least `(2nℓ)²`. -/
private lemma displacement_bounds {ℓ : ℝ} {β : ℂ} (hβ : |β.re| + |β.im| ≤ ℓ) (n : ℕ) :
    0 ≤ ((2 * n + 1) * ℓ + β : ℂ).re ∧ (2 * n * ℓ) ^ 2 ≤ ((((2 * n + 1) * ℓ + β : ℂ)) ^ 2).re := by
  have hre : ((2 * n + 1) * ℓ + β : ℂ).re = (2 * n + 1) * ℓ + β.re := by simp
  have him : ((2 * n + 1) * ℓ + β : ℂ).im = β.im := by simp
  rw [sq ((2 * n + 1) * ℓ + β : ℂ), mul_re, hre, him]
  have h1 := neg_abs_le β.re
  have h2 := abs_nonneg β.im
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hℓ : 0 ≤ ℓ := (add_nonneg (abs_nonneg _) h2).trans hβ
  have hA : 2 * n * ℓ + |β.im| ≤ (2 * n + 1) * ℓ + β.re := by linarith
  have hB : 0 ≤ 2 * n * ℓ + |β.im| := by positivity
  refine ⟨hB.trans hA, ?_⟩
  nlinarith [mul_self_le_mul_self hB hA, sq_abs β.im, mul_nonneg (mul_nonneg hn hℓ) h2]

/-- For `|Re β| + |Im β| ≤ ℓ` the displacement `(2n+1)ℓ - β` has nonnegative real part, and the
real part of its square is at least `(2nℓ)²`. -/
private lemma displacement_sub_bounds {ℓ : ℝ} {β : ℂ} (hβ : |β.re| + |β.im| ≤ ℓ) (n : ℕ) :
    0 ≤ ((2 * n + 1) * ℓ - β : ℂ).re ∧ (2 * n * ℓ) ^ 2 ≤ ((((2 * n + 1) * ℓ - β : ℂ)) ^ 2).re := by
  simpa only [sub_eq_add_neg] using
    displacement_bounds (β := -β) (by simpa only [neg_re, neg_im, abs_neg] using hβ) n

/-- The Laplace transform of one image pair is a term of a geometric series. -/
private lemma hasLaplace_imagePair {s c β : ℂ} {ℓ : ℝ} (hs : 0 < s.re)
    (hβ : |β.re| + |β.im| ≤ ℓ) (n : ℕ) :
    HasLaplace (fun t ↦ ℓ * imagePair c β ℓ n t) s
      (ℓ / s ^ (1 / 2 : ℂ) * cexp (-(ℓ * s ^ (1 / 2 : ℂ))) *
        (cexp (β * s ^ (1 / 2 : ℂ)) + c * cexp (-(β * s ^ (1 / 2 : ℂ)))) *
        (c * cexp (-(2 * ℓ * s ^ (1 / 2 : ℂ)))) ^ n) := by
  obtain ⟨hm₁, hm₂⟩ := displacement_sub_bounds hβ n
  obtain ⟨hp₁, hp₂⟩ := displacement_bounds hβ n
  have hm := hasLaplace_gaussImage ((sq_nonneg _).trans hm₂) hm₁ hs
  have hp := hasLaplace_gaussImage ((sq_nonneg _).trans hp₂) hp₁ hs
  convert ((hm.add (hp.const_smul c)).const_smul (c ^ n)).const_smul (ℓ : ℂ) using 1
  · funext t
    simp only [imagePair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have he (x : ℂ) : cexp (-(((2 * n + 1) * ℓ + x) * s ^ (1 / 2 : ℂ))) =
        cexp (-(ℓ * s ^ (1 / 2 : ℂ))) * cexp (-(x * s ^ (1 / 2 : ℂ))) *
          cexp (-(2 * ℓ * s ^ (1 / 2 : ℂ))) ^ n := by
      rw [← exp_natCast_mul, ← exp_add, ← exp_add]
      congr 1
      ring
    rw [sub_eq_add_neg, he, he, neg_mul, neg_neg, mul_pow]
    simp only [smul_eq_mul]
    ring

/-- At positive time the Laplace integrand of an image pair is bounded by twice that of the image
at the real displacement `2nℓ` and the real Laplace parameter `Re s`. -/
private lemma norm_cexp_mul_imagePair_le {s c β : ℂ} {ℓ t : ℝ} (ht : 0 < t)
    (hβ : |β.re| + |β.im| ≤ ℓ) (hc : ‖c‖ ≤ 1) (n : ℕ) :
    ‖cexp (-s * t) * (ℓ * imagePair c β ℓ n t)‖ ≤ 2 * ℓ * (Real.exp (-(s.re * t)) *
      (π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * n * ℓ) ^ 2 / (4 * t))) := by
  have hℓ : 0 ≤ ℓ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hβ
  have hm := norm_cexp_mul_gaussImage_le (s := s) ht (displacement_sub_bounds hβ n).2
  have hp := norm_cexp_mul_gaussImage_le (s := s) ht (displacement_bounds hβ n).2
  have hcn : ‖c ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
  have hX : ‖cexp (-s * t) * (c ^ n * (gaussImage ((2 * n + 1) * ℓ - β) t +
      c * gaussImage ((2 * n + 1) * ℓ + β) t))‖ ≤
        ‖cexp (-s * t) * gaussImage ((2 * n + 1) * ℓ - β) t‖ +
          ‖cexp (-s * t) * gaussImage ((2 * n + 1) * ℓ + β) t‖ := by
    calc _ = ‖c ^ n‖ * ‖cexp (-s * t) * gaussImage ((2 * n + 1) * ℓ - β) t +
          c * (cexp (-s * t) * gaussImage ((2 * n + 1) * ℓ + β) t)‖ := by
          rw [← norm_mul]
          congr 1
          ring
      _ ≤ 1 * (‖cexp (-s * t) * gaussImage ((2 * n + 1) * ℓ - β) t‖ +
          ‖c‖ * ‖cexp (-s * t) * gaussImage ((2 * n + 1) * ℓ + β) t‖) := by
          gcongr
          exact (norm_add_le _ _).trans_eq (by rw [norm_mul c])
      _ ≤ _ := by nlinarith [norm_nonneg (cexp (-s * t) * gaussImage ((2 * n + 1) * ℓ + β) t)]
  rw [imagePair, mul_left_comm, norm_mul, norm_real, Real.norm_of_nonneg hℓ]
  nlinarith

/-- The absolute Laplace integral of one image pair decays geometrically in `n`. -/
private lemma integral_norm_imagePair_le {s c β : ℂ} {ℓ : ℝ} (hs : 0 < s.re)
    (hβ : |β.re| + |β.im| ≤ ℓ) (hc : ‖c‖ ≤ 1) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖cexp (-s * t) * (ℓ * imagePair c β ℓ n t)‖ ≤
      2 * ℓ * ‖cexp (-(2 * ℓ * (s.re : ℂ) ^ (1 / 2 : ℂ)))‖ ^ n /
        ‖(s.re : ℂ) ^ (1 / 2 : ℂ)‖ := by
  have hℓ : 0 ≤ ℓ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hβ
  have hb := hasLaplace_gaussImage (a := ((2 * n * ℓ : ℝ) : ℂ)) (s := s.re)
    (by rw [← ofReal_pow, ofReal_re]; positivity) (by rw [ofReal_re]; positivity)
    (by rwa [ofReal_re])
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ‖cexp (-s * t) * (ℓ * imagePair c β ℓ n t)‖ ≤
      2 * ℓ * (cexp (-(s.re : ℂ) * t) • gaussImage ((2 * n * ℓ : ℝ) : ℂ) t).re := fun t ht ↦ by
    -- at real parameters the integrand of the image is real
    have hre : (cexp (-(s.re : ℂ) * t) * gaussImage ((2 * n * ℓ : ℝ) : ℂ) t).re =
        Real.exp (-(s.re * t)) * (π * t) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(2 * n * ℓ) ^ 2 / (4 * t)) := by
      generalize (2 * n * ℓ : ℝ) = b
      rw [gaussImage, ← ofReal_re (_ * _ * _)]
      push_cast [ofReal_cpow (le_of_lt (mul_pos Real.pi_pos ht))]
      ring_nf
    rw [smul_eq_mul, hre]
    exact norm_cexp_mul_imagePair_le ht hβ hc n
  have hint := hb.integrable
  calc ∫ t in Ioi (0 : ℝ), ‖cexp (-s * t) * (ℓ * imagePair c β ℓ n t)‖
      ≤ ∫ t in Ioi (0 : ℝ),
          2 * ℓ * (cexp (-(s.re : ℂ) * t) • gaussImage ((2 * n * ℓ : ℝ) : ℂ) t).re :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hint.re.const_mul _) ((ae_restrict_mem measurableSet_Ioi).mono hbound)
    _ = 2 * ℓ * (cexp (-(((2 * n * ℓ : ℝ) : ℂ) * (s.re : ℂ) ^ (1 / 2 : ℂ))) /
          (s.re : ℂ) ^ (1 / 2 : ℂ)).re := by
        rw [integral_const_mul, ← hb.integral_eq]
        congr 1
        exact integral_re hint
    _ ≤ 2 * ℓ * ‖cexp (-(((2 * n * ℓ : ℝ) : ℂ) * (s.re : ℂ) ^ (1 / 2 : ℂ))) /
          (s.re : ℂ) ^ (1 / 2 : ℂ)‖ := by
        gcongr
        exact re_le_norm _
    _ = _ := by
        rw [norm_div, ← norm_pow, ← exp_natCast_mul, mul_div_assoc]
        congr 4
        push_cast
        ring

/-- A function that is, at each positive time, the sum of the image pairs with weight `c`,
`‖c‖ ≤ 1`, has the sum of their geometric series as its Laplace transform. -/
private lemma hasLaplace_of_hasSum_imagePair {s c β : ℂ} {ℓ : ℝ} {f : ℝ → ℂ} (hs : 0 < s.re)
    (hβ : |β.re| + |β.im| ≤ ℓ) (hc : ‖c‖ ≤ 1)
    (hf : ∀ t > 0, HasSum (fun n ↦ ℓ * imagePair c β ℓ n t) (f t)) :
    HasLaplace f s (ℓ / s ^ (1 / 2 : ℂ) * cexp (-(ℓ * s ^ (1 / 2 : ℂ))) *
      (cexp (β * s ^ (1 / 2 : ℂ)) + c * cexp (-(β * s ^ (1 / 2 : ℂ)))) /
        (1 - c * cexp (-(2 * ℓ * s ^ (1 / 2 : ℂ))))) := by
  obtain hℓ | rfl := ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hβ).lt_or_eq
  swap
  · -- for `ℓ = 0` every image pair carries the factor `ℓ`, so `f = 0` on `(0, ∞)`
    have hf0 : EqOn f 0 (Ioi 0) := fun t ht ↦
      (hf t ht).unique (by simpa only [ofReal_zero, zero_mul, Pi.zero_apply] using hasSum_zero)
    simpa using (hasLaplace_congr_Ioi hf0).2 (hasLaplace_fun_zero s)
  -- the ratio `‖e^{-2ℓ√z}‖ < 1` for `Re z > 0`
  have hratio {z : ℂ} (hz : 0 < z.re) : ‖cexp (-(2 * ℓ * z ^ (1 / 2 : ℂ)))‖ < 1 := by
    have hr := (cpow_one_half_re_pos_iff z).2 (Or.inl hz)
    have he : (-(2 * ℓ * z ^ (1 / 2 : ℂ))).re = -(2 * ℓ * (z ^ (1 / 2 : ℂ)).re) := by
      simp [mul_re]
    rw [norm_exp, Real.exp_lt_one_iff, he]
    nlinarith
  have hq : ‖c * cexp (-(2 * ℓ * s ^ (1 / 2 : ℂ)))‖ < 1 := by
    rw [norm_mul]
    nlinarith [hratio hs, norm_nonneg (cexp (-(2 * ℓ * s ^ (1 / 2 : ℂ))))]
  have hint (n : ℕ) := (hasLaplace_imagePair (c := c) hs hβ n).integrable
  have hsum : Summable fun n : ℕ ↦
      ∫ t in Ioi (0 : ℝ), ‖cexp (-s * t) • (ℓ * imagePair c β ℓ n t)‖ :=
    (((summable_geometric_of_lt_one (norm_nonneg _)
      (hratio (z := s.re) (by rwa [ofReal_re]))).mul_left (2 * ℓ)).div_const _).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun n ↦ integral_norm_imagePair_le hs hβ hc n
  have hae : ∀ᵐ (t : ℝ) ∂volume.restrict (Ioi (0 : ℝ)),
      HasSum (fun n ↦ cexp (-s * t) • (ℓ * imagePair c β ℓ n t)) (cexp (-s * t) • f t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hf t ht).mul_left _
  refine HasLaplace.intro (integrable_of_hasSum_of_summable_integral_norm hint hsum hae) ?_
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  rw [integral_congr_ae (hae.mono fun t ht ↦ ht.tsum_eq)] at h
  refine h.unique ?_
  simp only [fun n ↦ (hasLaplace_imagePair (c := c) hs hβ n).integral_eq, div_eq_mul_inv]
  exact (hasSum_geometric_of_norm_lt_one hq).mul_left _

/-- The sum `a e^{-u}(e^v + c e^{-v}) / (1 - c e^{-2u})` of the geometric series of the image
pairs, with the factor `e^{-u}` cancelled. -/
private lemma image_quotient (a c u v : ℂ) :
    a * cexp (-u) * (cexp v + c * cexp (-v)) / (1 - c * cexp (-(2 * u))) =
      a * ((cexp v + c * cexp (-v)) / (cexp u - c * cexp (-u))) := by
  have hden : 1 - c * cexp (-(2 * u)) = cexp (-u) * (cexp u - c * cexp (-u)) := by
    rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_left_comm, ← exp_add]
    ring_nf
  rw [hden, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (exp_ne_zero _)]

/-- The shifted spatial argument `(ℓ + β)π/(2ℓ)` is `βπ/(2ℓ) + π/2` for `ℓ ≠ 0`. -/
private lemma add_mul_pi_div {ℓ : ℝ} (hℓ : ℓ ≠ 0) (β : ℂ) :
    (ℓ + β) * π / (2 * ℓ) = β * π / (2 * ℓ) + π / 2 := by
  have := ofReal_ne_zero.2 hℓ
  field_simp
  ring

/-! ### The transforms -/

/-- **The Laplace transform of `θ₄`** (DLMF 20.10.5). For `Re s > 0` and
`|Re β| + |Im β| ≤ ℓ`, the function `t ↦ e^{-st} θ₄(βπ/(2ℓ)|iπt/ℓ²)` is integrable on `(0, ∞)`
and its integral is `(ℓ/√s) cosh(β√s) / sinh(ℓ√s)`, with the principal square root. -/
theorem integral_exp_mul_jacobiThetaFour {s β : ℂ} {ℓ : ℝ} (hs : 0 < s.re)
    (hβ : |β.re| + |β.im| ≤ ℓ) :
    IntegrableOn
        (fun t : ℝ ↦ cexp (-s * t) * jacobiThetaFour (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-s * t) * jacobiThetaFour (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
        ℓ / s ^ (1 / 2 : ℂ) * Complex.cosh (β * s ^ (1 / 2 : ℂ)) /
          Complex.sinh (ℓ * s ^ (1 / 2 : ℂ)) := by
  obtain hℓ | rfl := ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hβ).lt_or_eq
  · have h := hasLaplace_of_hasSum_imagePair (c := 1) hs hβ (by simp)
      fun t ht ↦ hasSum_jacobiThetaFour_imagePair hℓ ht β
    rw [mul_assoc (2 : ℂ), image_quotient, one_mul, one_mul, ← two_cosh, ← two_sinh,
      mul_div_mul_left _ _ two_ne_zero, ← mul_div_assoc] at h
    exact ⟨by simpa only [smul_eq_mul] using h.integrableOn,
      by simpa only [smul_eq_mul] using h.integral_eq⟩
  · simp [jacobiThetaFour_undef]

/-- **The Laplace transform of `θ₃`** (DLMF 20.10.5). For `Re s > 0` and
`|Re β| + |Im β| ≤ ℓ`, the function `t ↦ e^{-st} θ₃((ℓ + β)π/(2ℓ)|iπt/ℓ²)` is integrable on
`(0, ∞)` and its integral is `(ℓ/√s) cosh(β√s) / sinh(ℓ√s)`, with the principal square root. -/
theorem integral_exp_mul_jacobiThetaThree {s β : ℂ} {ℓ : ℝ} (hs : 0 < s.re)
    (hβ : |β.re| + |β.im| ≤ ℓ) :
    IntegrableOn
        (fun t : ℝ ↦ cexp (-s * t) * jacobiThetaThree ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ),
          cexp (-s * t) * jacobiThetaThree ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
        ℓ / s ^ (1 / 2 : ℂ) * Complex.cosh (β * s ^ (1 / 2 : ℂ)) /
          Complex.sinh (ℓ * s ^ (1 / 2 : ℂ)) := by
  have he (t : ℝ) : jacobiThetaThree ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
      jacobiThetaFour (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp [jacobiThetaThree_undef, jacobiThetaFour_undef]
    · rw [add_mul_pi_div hℓ, jacobiThetaThree_add_pi_div_two]
  simpa only [he] using integral_exp_mul_jacobiThetaFour hs hβ

/-- **The Laplace transform of `θ₁`** (DLMF 20.10.4). For `Re s > 0` and
`|Re β| + |Im β| ≤ ℓ`, the function `t ↦ e^{-st} θ₁(βπ/(2ℓ)|iπt/ℓ²)` is integrable on `(0, ∞)`
and its integral is `(ℓ/√s) sinh(β√s) / cosh(ℓ√s)`, with the principal square root. -/
theorem integral_exp_mul_jacobiThetaOne {s β : ℂ} {ℓ : ℝ} (hs : 0 < s.re)
    (hβ : |β.re| + |β.im| ≤ ℓ) :
    IntegrableOn
        (fun t : ℝ ↦ cexp (-s * t) * jacobiThetaOne (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-s * t) * jacobiThetaOne (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
        ℓ / s ^ (1 / 2 : ℂ) * Complex.sinh (β * s ^ (1 / 2 : ℂ)) /
          Complex.cosh (ℓ * s ^ (1 / 2 : ℂ)) := by
  obtain hℓ | rfl := ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hβ).lt_or_eq
  · have h := hasLaplace_of_hasSum_imagePair (c := -1) hs hβ (by simp)
      fun t ht ↦ hasSum_jacobiThetaOne_imagePair hℓ ht β
    rw [mul_assoc (2 : ℂ), image_quotient, neg_one_mul, neg_one_mul, sub_neg_eq_add,
      ← sub_eq_add_neg, ← two_sinh, ← two_cosh, mul_div_mul_left _ _ two_ne_zero,
      ← mul_div_assoc] at h
    exact ⟨by simpa only [smul_eq_mul] using h.integrableOn,
      by simpa only [smul_eq_mul] using h.integral_eq⟩
  · simp [jacobiThetaOne_undef]

/-- **The Laplace transform of `θ₂`** (DLMF 20.10.4). For `Re s > 0` and
`|Re β| + |Im β| ≤ ℓ`, the function `t ↦ e^{-st} θ₂((ℓ + β)π/(2ℓ)|iπt/ℓ²)` is integrable on
`(0, ∞)` and its integral is `-(ℓ/√s) sinh(β√s) / cosh(ℓ√s)`, with the principal square root. -/
theorem integral_exp_mul_jacobiThetaTwo {s β : ℂ} {ℓ : ℝ} (hs : 0 < s.re)
    (hβ : |β.re| + |β.im| ≤ ℓ) :
    IntegrableOn
        (fun t : ℝ ↦ cexp (-s * t) * jacobiThetaTwo ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ),
          cexp (-s * t) * jacobiThetaTwo ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
        -(ℓ / s ^ (1 / 2 : ℂ) * Complex.sinh (β * s ^ (1 / 2 : ℂ)) /
          Complex.cosh (ℓ * s ^ (1 / 2 : ℂ))) := by
  have he (t : ℝ) : jacobiThetaTwo ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
      -jacobiThetaOne (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp [jacobiThetaTwo_undef, jacobiThetaOne_undef]
    · rw [add_mul_pi_div hℓ, jacobiThetaTwo_add_pi_div_two]
  obtain ⟨h₁, h₂⟩ := integral_exp_mul_jacobiThetaOne hs hβ
  simp only [he, mul_neg, integral_neg, h₂]
  exact ⟨h₁.neg, trivial⟩

end TauCeti
