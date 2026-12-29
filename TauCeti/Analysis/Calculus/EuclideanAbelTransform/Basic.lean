/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.Analysis.SpecialFunctions.Integrals.HalfLineRational
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Semicircle
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# The Euclidean Abel transform of a radial profile

The Abel transform of a function `f` on `(0, ∞)` is
`𝒜f(x) = 2 ∫_x^∞ r (r² - x²)^(-1/2) f(r) dr`. It is the projection onto a line of the radial
function `y ↦ f(|y|)` on the Euclidean plane: the substitution `r² = s² + x²` gives
`𝒜f(x) = 2 ∫_0^∞ f(√(s² + x²)) ds`, the integral of `f(|·|)` along the line at distance `|x|` from
the origin. The Abel transform of real hyperbolic space, `TauCeti.abelTransform`, has another
kernel.

The classical definition is for `x > 0`. In Mathlib's convention the real power of exponent `-1/2`
of a nonpositive number is `0`, so for `x < 0` the part `r ≤ |x|` of the range of integration does
not contribute and the transform is an even function on `ℝ`. No integrability is assumed below:
where the integral diverges the transform is `0` by convention, and the identities hold with that
value.

## Main definitions

* `TauCeti.euclideanAbelTransform`: the Abel transform `𝒜f`.

## Main results

* `TauCeti.euclideanAbelTransform_eq_integral_sqrt`: `𝒜f(x) = 2 ∫_0^∞ f(√(s² + x²)) ds`.
* `TauCeti.euclideanAbelTransform_congr`: `𝒜f(x)` depends only on the values of `f` on `(|x|, ∞)`.
* `TauCeti.euclideanAbelTransform_eq_integral_Ioi`: for `0 ≤ r ≤ x`, `𝒜f(x)` as an integral over
  `(r, ∞)` against `s f(s)`.
* `TauCeti.euclideanAbelTransform_neg`, `TauCeti.euclideanAbelTransform_const_smul`: `𝒜f` is even,
  and `𝒜` commutes with scalar multiplication.
* `TauCeti.euclideanAbelTransform_exp_neg_mul_sq`: `𝒜[e^(-b r²)](x) = √(π / b) e^(-b x²)`, and its
  case `b = π`, `TauCeti.euclideanAbelTransform_gaussian`: `e^(-π r²)` is a fixed point.
* `TauCeti.euclideanAbelTransform_sq_mul_exp_neg_mul_sq`:
  `𝒜[r² e^(-b r²)](x) = √(π / b) (x² + 1 / (2b)) e^(-b x²)`.
* `TauCeti.euclideanAbelTransform_indicator`: the indicator of `[0, a)` has the transform
  `2 √(a² - x²)`, the length of the chord of the disc of radius `a` at distance `|x|` from the
  centre, which is `0` for `|x| ≥ a`.
* `TauCeti.euclideanAbelTransform_sqrt_sq_sub_sq`: the half-ball profile `√(a² - r²)` has the
  transform `(π / 2) (a² - x²)` for `|x| ≤ |a|`, and `0` for `|x| ≥ |a|`.
* `TauCeti.euclideanAbelTransform_inv_sq_add_sq`: `𝒜[(a² + r²)⁻¹](x) = π / √(a² + x²)`.

## References

* S. R. Deans, *Radon and Abel transforms*, in A. D. Poularikas (ed.), *The Transforms and
  Applications Handbook*, 3rd ed., CRC Press, 2010, Chapter 8, (8.118c), p. 8-24, and
  (8.130)–(8.134), pp. 8-28–8-29.
* R. N. Bracewell, *The Fourier Transform and Its Applications*, 2nd ed., McGraw-Hill, 1978,
  Chapter 12, pp. 262–265.
* Adapted from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>),
  `SFIT/FractionalIntegral/AbelTransform.lean` (`abelTransform_gaussian`, `abelTransform_indicator`,
  `abelTransform_inv_sq_add_sq`).
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Abel transform** of a radial profile `f`,
`𝒜f(x) = 2 ∫_x^∞ r (r² - x²)^(-1/2) f(r) dr`. It is meant for `x > 0` and is `0` by convention
where the integral diverges. -/
noncomputable def euclideanAbelTransform (f : ℝ → F) (x : ℝ) : F :=
  (2 : ℝ) • ∫ r in Ioi x, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r

/-- The defining formula of `TauCeti.euclideanAbelTransform`. -/
theorem euclideanAbelTransform_def (f : ℝ → F) (x : ℝ) :
    euclideanAbelTransform f x =
      (2 : ℝ) • ∫ r in Ioi x, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r :=
  (rfl)

/-- The Abel transform at `x` is the integral of `f(|·|)` along a line at distance `|x|` from the
origin of the plane: `𝒜f(x) = 2 ∫_0^∞ f(√(s² + x²)) ds`, for every real `x`. -/
theorem euclideanAbelTransform_eq_integral_sqrt (f : ℝ → F) (x : ℝ) :
    euclideanAbelTransform f x = (2 : ℝ) • ∫ s in Ioi 0, f √(s ^ 2 + x ^ 2) := by
  -- the weight vanishes for `x < r ≤ |x|`
  have hzero : ∀ r ∈ Ioi x \ Ioi |x|, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r = 0 := by
    rintro r ⟨hxr, hr⟩
    have hr' : |r| ≤ |x| := abs_le.2 ⟨by linarith [mem_Ioi.1 hxr, neg_abs_le x], not_lt.1 hr⟩
    rw [← neg_div, ← Real.inv_sqrt_eq_rpow, Real.sqrt_eq_zero_of_nonpos
      (sub_nonpos.2 (sq_le_sq.2 hr')), inv_zero, mul_zero, zero_smul]
  have hpos {s : ℝ} (hs : s ∈ Ioi (0 : ℝ)) : 0 < s ^ 2 + x ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos hs 2) (sq_nonneg x)
  have hinj : InjOn (fun s : ℝ ↦ √(s ^ 2 + x ^ 2)) (Ioi 0) := by
    intro s hs t ht hst
    have h := (Real.sqrt_inj (hpos hs).le (hpos ht).le).1 hst
    exact (sq_eq_sq₀ (le_of_lt hs) (le_of_lt ht)).1 (add_right_cancel h)
  rw [euclideanAbelTransform_def, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (le_abs_self x)) hzero, ← Real.image_sqrt_sq_add_sq_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun s hs ↦
      (Real.hasDerivAt_sqrt_sq_add s (hpos hs).ne').hasDerivWithinAt) hinj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  -- the Jacobian `s / r` cancels the weight `r / s`
  have hs0 : 0 < s := hs
  have hr : 0 < √(s ^ 2 + x ^ 2) := Real.sqrt_pos.2 (hpos hs)
  have hweight : |s / √(s ^ 2 + x ^ 2)| * (√(s ^ 2 + x ^ 2) *
      (√(s ^ 2 + x ^ 2) ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [Real.sq_sqrt (hpos hs).le, add_sub_cancel_right, ← neg_div, ← Real.inv_sqrt_eq_rpow,
      Real.sqrt_sq hs0.le, abs_of_pos (div_pos hs0 hr)]
    field_simp
  simp only [smul_smul, hweight, one_smul]

/-- The Abel transform at `x` depends only on the values of the function on `(|x|, ∞)`. -/
theorem euclideanAbelTransform_congr {f g : ℝ → F} {x : ℝ} (h : EqOn f g (Ioi |x|)) :
    euclideanAbelTransform f x = euclideanAbelTransform g x := by
  rw [euclideanAbelTransform_eq_integral_sqrt, euclideanAbelTransform_eq_integral_sqrt]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
    h (Real.image_sqrt_sq_add_sq_Ioi x ▸ mem_image_of_mem _ hs)

/-- The Abel transform is an even function. -/
@[simp]
theorem euclideanAbelTransform_neg (f : ℝ → F) (x : ℝ) :
    euclideanAbelTransform f (-x) = euclideanAbelTransform f x := by
  rw [euclideanAbelTransform_eq_integral_sqrt, euclideanAbelTransform_eq_integral_sqrt, neg_sq]

/-- The Abel transform commutes with scalar multiplication. -/
theorem euclideanAbelTransform_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (c : 𝕜) (f : ℝ → F) (x : ℝ) :
    euclideanAbelTransform (fun r ↦ c • f r) x = c • euclideanAbelTransform f x := by
  -- `c • ·` is additive and continuous, hence `ℝ`-linear
  have : SMulCommClass ℝ 𝕜 F :=
    ⟨fun r c v ↦
      (map_real_smul (DistribSMul.toAddMonoidHom F c) (continuous_const_smul c) r v).symm⟩
  simp only [euclideanAbelTransform_eq_integral_sqrt, integral_smul, smul_comm (2 : ℝ) c]

/-- For `0 ≤ r ≤ x` the Abel transform is an integral over `(r, ∞)`,
`𝒜f(x) = 2 ∫_r^∞ (s² - x²)^(-1/2) s f(s) ds`, since `√(s² - x²) = 0` for `r < s ≤ x`. -/
theorem euclideanAbelTransform_eq_integral_Ioi {r x : ℝ} (hr : 0 ≤ r) (hrx : r ≤ x)
    (f : ℝ → F) :
    euclideanAbelTransform f x = (2 : ℝ) • ∫ s in Ioi r, (√(s ^ 2 - x ^ 2))⁻¹ • (s • f s) := by
  rw [euclideanAbelTransform_def, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi hrx) fun s ⟨hrs, hsx⟩ ↦ ?_]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [← neg_div, ← Real.inv_sqrt_eq_rpow]
    module
  · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ (hr.trans (le_of_lt hrs))
      (not_lt.1 hsx) 2)), inv_zero, zero_smul]

/-! ### Transform pairs -/

/-- The Abel transform of a Gaussian: `𝒜[e^(-b r²)](x) = √(π / b) e^(-b x²)`. For `b ≤ 0` the
integral diverges and both sides are `0` by convention. -/
theorem euclideanAbelTransform_exp_neg_mul_sq (b x : ℝ) :
    euclideanAbelTransform (fun r ↦ Real.exp (-b * r ^ 2)) x =
      √(π / b) * Real.exp (-b * x ^ 2) := by
  have h (s : ℝ) : Real.exp (-b * √(s ^ 2 + x ^ 2) ^ 2) =
      Real.exp (-b * s ^ 2) * Real.exp (-b * x ^ 2) := by
    rw [Real.sq_sqrt (by positivity), mul_add, Real.exp_add]
  simp only [euclideanAbelTransform_eq_integral_sqrt, h, integral_mul_const, integral_gaussian_Ioi,
    smul_eq_mul]
  ring

/-- The Gaussian `e^(-π r²)` is a fixed point of the Abel transform. -/
theorem euclideanAbelTransform_gaussian (x : ℝ) :
    euclideanAbelTransform (fun r ↦ Real.exp (-(π * r ^ 2))) x = Real.exp (-(π * x ^ 2)) := by
  simpa [Real.pi_ne_zero] using euclideanAbelTransform_exp_neg_mul_sq π x

/-- The Abel transform of `r² e^(-b r²)` is `√(π / b) (x² + 1 / (2b)) e^(-b x²)`. For `b ≤ 0` the
integral diverges and both sides are `0` by convention. -/
theorem euclideanAbelTransform_sq_mul_exp_neg_mul_sq (b x : ℝ) :
    euclideanAbelTransform (fun r ↦ r ^ 2 * Real.exp (-b * r ^ 2)) x =
      √(π / b) * (x ^ 2 + 1 / (2 * b)) * Real.exp (-b * x ^ 2) := by
  have h (s : ℝ) : √(s ^ 2 + x ^ 2) ^ 2 * Real.exp (-b * √(s ^ 2 + x ^ 2) ^ 2) =
      (s ^ 2 * Real.exp (-b * s ^ 2) + x ^ 2 * Real.exp (-b * s ^ 2)) *
        Real.exp (-b * x ^ 2) := by
    rw [Real.sq_sqrt (by positivity), mul_add, Real.exp_add]
    ring
  simp only [euclideanAbelTransform_eq_integral_sqrt, h, integral_mul_const, smul_eq_mul]
  rcases le_or_gt b 0 with hb | hb
  · -- the first of the two nonnegative terms is not integrable
    rw [integral_undef, Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos
      Real.pi_nonneg hb)]
    · simp
    refine mt (fun hi ↦ ?_) hb.not_gt
    refine (integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff 2).1 (hi.mono' (by fun_prop) ?_)
    refine ae_of_all _ fun s ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  · have h₂ := integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq b 1
    simp only [mul_one, pow_one, Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat,
      Nat.cast_one] at h₂
    rw [integral_add ((integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff 2).2 hb)
      ((integrableOn_Ioi_exp_neg_mul_sq_iff.2 hb).const_mul _), integral_const_mul,
      integral_gaussian_Ioi, h₂]
    field_simp
    ring

/-- The Abel transform of the indicator of `[0, a)`, `a ≥ 0`, is `2 √(a² - x²)`, the length of the
chord of the disc of radius `a` at distance `|x|` from its centre. For `|x| ≥ a` it is `0`, since
`Real.sqrt` vanishes on nonpositive numbers. -/
theorem euclideanAbelTransform_indicator {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    euclideanAbelTransform ((Ico 0 a).indicator fun _ ↦ (1 : ℝ)) x = 2 * √(a ^ 2 - x ^ 2) := by
  have h : EqOn (fun s : ℝ ↦ (Ico 0 a).indicator (fun _ ↦ (1 : ℝ)) √(s ^ 2 + x ^ 2))
      ((Iio √(a ^ 2 - x ^ 2)).indicator fun _ ↦ 1) (Ioi 0) := by
    intro s hs
    have hiff : √(s ^ 2 + x ^ 2) ∈ Ico 0 a ↔ s ∈ Iio √(a ^ 2 - x ^ 2) := by
      rw [mem_Iio, Real.lt_sqrt (le_of_lt hs), lt_sub_iff_add_lt, mem_Ico,
        Real.sqrt_lt (by positivity) ha, and_iff_right (Real.sqrt_nonneg _)]
    simp only [indicator_apply, hiff]
  rw [euclideanAbelTransform_eq_integral_sqrt, setIntegral_congr_fun measurableSet_Ioi h,
    setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
    Real.volume_real_Ioo_of_le (Real.sqrt_nonneg _)]
  simp

/-- The Abel transform of `√(a² - r²)`, the height of the half-ball of radius `|a|` above the point
at distance `r` from its centre, is `(π / 2) (a² - x²)` for `|x| ≤ |a|`, the area of a half-disc,
and `0` for `|x| ≥ |a|`. A cut-off to `r < |a|` is not needed, since `Real.sqrt` vanishes on
nonpositive numbers. -/
theorem euclideanAbelTransform_sqrt_sq_sub_sq (a x : ℝ) :
    euclideanAbelTransform (fun r ↦ √(a ^ 2 - r ^ 2)) x = π / 2 * max (a ^ 2 - x ^ 2) 0 := by
  set R := √(a ^ 2 - x ^ 2)
  have hR : R ^ 2 = max (a ^ 2 - x ^ 2) 0 := Real.sq_sqrt'
  have h (s : ℝ) : √(a ^ 2 - √(s ^ 2 + x ^ 2) ^ 2) = √(R ^ 2 - s ^ 2) := by
    rw [Real.sq_sqrt (by positivity), hR]
    rcases le_total 0 (a ^ 2 - x ^ 2) with hax | hax
    · rw [max_eq_left hax]
      congr 1
      ring
    · rw [max_eq_right hax, Real.sqrt_eq_zero_of_nonpos, Real.sqrt_eq_zero_of_nonpos] <;>
        nlinarith [sq_nonneg s]
  have hzero : ∀ s ∈ Ioi 0 \ Ioc 0 R, √(R ^ 2 - s ^ 2) = 0 := by
    intro s ⟨hs, hsR⟩
    have hRs : R ≤ s := (not_le.1 fun h ↦ hsR ⟨hs, h⟩).le
    exact Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ (Real.sqrt_nonneg _) hRs 2))
  simp only [euclideanAbelTransform_eq_integral_sqrt, h]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hzero,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg _),
    integral_sqrt_const_sq_sub_sq_right (Real.sqrt_nonneg _), ← hR]
  simp only [zero_div, Real.arccos_zero, zero_mul, sub_zero, smul_eq_mul]
  ring

/-- The Abel transform of `(a² + r²)⁻¹` is `π / √(a² + x²)`. For `a = x = 0` the integral diverges
and both sides are `0` by convention. -/
theorem euclideanAbelTransform_inv_sq_add_sq (a x : ℝ) :
    euclideanAbelTransform (fun r ↦ (a ^ 2 + r ^ 2)⁻¹) x = π / √(a ^ 2 + x ^ 2) := by
  have h (s : ℝ) : (a ^ 2 + √(s ^ 2 + x ^ 2) ^ 2)⁻¹ = (s ^ 2 + √(a ^ 2 + x ^ 2) ^ 2)⁻¹ := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  simp only [euclideanAbelTransform_eq_integral_sqrt, h, integral_Ioi_inv_sq_add_sq,
    abs_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul]
  rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]

end TauCeti
