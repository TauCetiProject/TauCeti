/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import TauCeti.Analysis.Distribution.DixmierMalliavin.ReciprocalProduct
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Fourier normalization for the real-line resolvent

The normalized exponential resolvent has Fourier multiplier
`(a² + (2πξ)²)⁻¹`. Rescaling it by `a²` gives the reciprocal quadratic factors
`(1 + (2πξ/a)²)⁻¹` that occur in Dixmier–Malliavin §2.2.
-/

open scoped ContDiff FourierTransform Real

namespace TauCeti

/-- The Fourier multiplier of the normalized kernel of `a² - D²`. -/
public theorem fourier_exponential_resolvent {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (↑(Real.exp (-a * |x|) / (2 * a)) : ℂ)) ξ =
      (((a ^ 2 + (2 * π * ξ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hk :
      (fun x : ℝ ↦ (↑(Real.exp (-a * |x|) / (2 * a)) : ℂ)) =
        (↑((2 * a)⁻¹) : ℂ) • (fun x : ℝ ↦ (↑(Real.exp (-(a * |x|))) : ℂ)) := by
    funext x
    simp only [neg_mul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, Complex.ofReal_mul]
  rw [hk, Real.fourier_const_smul, Pi.smul_apply, fourier_exp_neg_mul_abs ha, smul_eq_mul,
    ← Complex.ofReal_mul]
  congr 1
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * a) ≠ 0), one_mul]

/-- The unit-mass exponential kernel supplies one reciprocal quadratic factor. -/
public theorem fourier_exponential_reciprocal_quadratic {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (↑(a / 2 * Real.exp (-a * |x|)) : ℂ)) ξ =
      (((1 + (2 * π * ξ / a) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hk :
      (fun x : ℝ ↦ (↑(a / 2 * Real.exp (-a * |x|)) : ℂ)) =
        (↑(a ^ 2) : ℂ) • (fun x : ℝ ↦ (↑(Real.exp (-a * |x|) / (2 * a)) : ℂ)) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [hk, Real.fourier_const_smul, Pi.smul_apply, fourier_exponential_resolvent ha, smul_eq_mul,
    ← Complex.ofReal_mul]
  congr 1
  field_simp [ha.ne']

namespace DixmierMalliavin

/-- The inverse Fourier transform of the reciprocal quadratic product is smooth. -/
public theorem contDiff_fourierInv_reciprocalQuadraticProduct (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 < w j) :
    ContDiff ℝ ∞ (𝓕⁻ (fun x ↦ (reciprocalQuadraticProduct w x : ℂ))) := by
  have he (x : ℝ) : reciprocalQuadraticProduct w (-x) = reciprocalQuadraticProduct w x := by
    simp only [reciprocalQuadraticProduct, neg_sq]
  simp only [Real.fourierInv_eq_fourier_comp_neg, he]
  refine Real.contDiff_fourier (fun n _ ↦ ?_)
  have hi := integrable_abs_pow_mul_reciprocalQuadraticProduct w hw h₀ n
  refine hi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  change |x| ^ n * reciprocalQuadraticProduct w x =
    ‖x‖ ^ n * ‖(reciprocalQuadraticProduct w x : ℂ)‖
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (reciprocalQuadraticProduct_pos w hw (fun j ↦ (h₀ j).le) x)]

end DixmierMalliavin

end TauCeti
