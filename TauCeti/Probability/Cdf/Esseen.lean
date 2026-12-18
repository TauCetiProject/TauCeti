/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Stieltjes
public import TauCeti.Probability.Cdf.Smoothing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Fejer
import TauCeti.NumberTheory.LSeries.HigherPole.SquaredSinc

/-!
# Esseen's smoothing inequality

Let `P` be a probability measure on `ℝ` with a first moment, and `g` an integrable signed density
with `∫ g = 1`, a first moment and `|g| ≤ m`. For every `T > 0` and every `x`,

`|cdf P x - ∫_{-∞}^{x} g| ≤ π⁻¹ ∫_{-T}^{T} ‖charFun P t - ĝ t‖ / |t| dt + 24 m / (π T)`,

where `ĝ = fourierStieltjes g` is the Fourier–Stieltjes transform of `g`
(`TauCeti.Probability.abs_cdf_sub_integral_le_smoothing`). The integrand is bounded, so the
integral is not a junk value
(`TauCeti.Probability.intervalIntegrable_norm_charFun_sub_fourierStieltjes_div`).

The real-variable half, `|Δ x| ≤ 2 c + 24 m / (π T)` whenever the difference `Δ = cdf P - G`
smoothed by the Pólya law `h_T` is bounded by `c`, is
`TauCeti.Probability.abs_cdf_sub_integral_Iic_le_of_abs_integral_polyaMeasure_le`. This file
supplies the Fourier half. By Fubini, the smoothed difference at `t` is
`∫ H(t - z) d(P - g)(z)` for the distribution function `H` of `h_T`. Its density is the cosine
transform of the triangle `1 - s / T` on `[0, T]` (`TauCeti.integral_one_sub_div_mul_cos_mul`), so
`H u - H 0 = π⁻¹ ∫_0^T (1 - s / T) u sinc (s u) ds`. Since `P - g` has mass `0`, a second
application of Fubini, justified by the first moments, gives the smoothed difference as
`π⁻¹ ∫_0^T (1 - s / T) B(s) ds`, where `s B(s) = ∫ sin (s (t - z)) d(P - g)(z)` is the imaginary
part of `-e^{-i s t} (charFun P s - ĝ s)`. Hence `c = π⁻¹ ∫_0^T ‖charFun P s - ĝ s‖ / s ds`, and
`2 c` is the integral over `[-T, T]` because the integrand is even.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019),
  Lemmas 3.4.18 and 3.4.19 and the inequality on p. 138.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer (1975), Theorem V.2, p. 109.
* C.-G. Esseen, *Fourier analysis of distribution functions. A mathematical study of the
  Laplace–Gaussian law*, Acta Math. 77 (1945), 1–125.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Complex
open TauCeti.HigherPoleTauberian

namespace TauCeti.Probability

variable {T : ℝ}

/-- `∫ v in 0..u, cos (s * v) = u * sinc (s * u)`. -/
private theorem integral_cos_mul_eq_mul_sinc (s u : ℝ) :
    ∫ v in 0..u, Real.cos (s * v) = u * sinc (s * u) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hs, integral_cos, mul_zero,
    Real.sin_zero, sub_zero, smul_eq_mul]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rw [sinc_of_ne_zero (mul_ne_zero hs hu)]
  field_simp

/-- The distribution function of the Pólya law `h_T`, relative to its value at `0`, as a cosine
transform of the triangle on `[0, T]`. -/
private theorem measureReal_polyaMeasure_Iic_sub (hT : 0 < T) (u : ℝ) :
    (polyaMeasure T).real (Iic u) - (polyaMeasure T).real (Iic 0) =
      π⁻¹ * ∫ s in 0..T, (1 - s / T) * (u * sinc (s * u)) := by
  rw [measureReal_polyaMeasure hT.le measurableSet_Iic.nullMeasurableSet,
    measureReal_polyaMeasure hT.le measurableSet_Iic.nullMeasurableSet,
    intervalIntegral.integral_Iic_sub_Iic (integrable_squaredSinc _).integrableOn
      (integrable_squaredSinc _).integrableOn]
  have hk (v : ℝ) :
      squaredSinc (T / 2) v = π⁻¹ * ∫ s in 0..T, (1 - s / T) * Real.cos (s * v) := by
    rw [integral_one_sub_div_mul_cos_mul, squaredSinc_def]
    ring_nf
  simp_rw [hk]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral_intervalIntegral_swap
    ((ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
      (Continuous.continuousOn (by fun_prop))).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_cos_mul_eq_mul_sinc]

/-- For `s ≠ 0`, `s * (u * sinc (s * u)) = sin (s * u)`. -/
private theorem mul_mul_sinc (s u : ℝ) (hs : s ≠ 0) :
    s * (u * sinc (s * u)) = Real.sin (s * u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rw [sinc_of_ne_zero (mul_ne_zero hs hu)]
  field_simp

variable {μ : Measure ℝ} {w : ℝ → ℝ}

/-- The weight `z ↦ exp (i s z) * w z` is integrable when `w` is. -/
private theorem integrable_cexp_mul (hw : Integrable w μ) (s : ℝ) :
    Integrable (fun z : ℝ ↦ cexp (s * z * I) * (w z : ℂ)) μ :=
  hw.ofReal.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun z ↦ by
    rw [← ofReal_mul, norm_exp_ofReal_mul_I])

/-- The integrand `(1 - s / T) * w z * (t - z) * sinc (s * (t - z))` of the frequency
representation is integrable on `[0, T] × ℝ`: it is dominated by
`|1 - s / T| (|t| |w z| + |z w z|)`. -/
private theorem integrable_uncurry_one_sub_div_mul (hw : Integrable w μ)
    (hzw : Integrable (fun z ↦ z * w z) μ) (t : ℝ) :
    Integrable (Function.uncurry fun s z ↦ (1 - s / T) * (w z * ((t - z) * sinc (s * (t - z)))))
      ((volume.restrict (uIoc 0 T)).prod μ) := by
  have h1 : Integrable (fun s : ℝ ↦ |1 - s / T|) (volume.restrict (uIoc 0 T)) :=
    intervalIntegrable_iff.1 (Continuous.intervalIntegrable (by fun_prop) 0 T)
  refine (h1.mul_prod ((hw.norm.const_mul |t|).add hzw.norm)).mono'
    ((Continuous.aestronglyMeasurable (f := fun p : ℝ × ℝ ↦ 1 - p.1 / T) (by fun_prop)).mul
      (hw.aestronglyMeasurable.comp_snd.mul (Continuous.aestronglyMeasurable
        (f := fun p : ℝ × ℝ ↦ (t - p.2) * sinc (p.1 * (t - p.2))) (by fun_prop))))
    (ae_of_all _ fun p ↦ ?_)
  obtain ⟨s, z⟩ := p
  simp only [Function.uncurry_apply_pair, Pi.add_apply, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (1 - s / T))
  have hs := abs_sinc_le_one (s * (t - z))
  have htz : |t - z| ≤ |t| + |z| := abs_sub _ _
  calc |w z| * (|t - z| * |sinc (s * (t - z))|) ≤ |w z| * (|t| + |z|) := by
        gcongr
        nlinarith [abs_nonneg (t - z), abs_nonneg (sinc (s * (t - z)))]
    _ = |t| * |w z| + |z| * |w z| := by ring

/-- **Smoothing a weighted distribution function by the Pólya law.** For a σ-finite measure `μ`
and a weight `w` with `w` and `z * w z` integrable, the function `y ↦ ∫ z in Iic (t - y), w z ∂μ`
smoothed by the Pólya law `h_T` is its value `(h_T)(Iic 0) * ∫ w` plus a weighted integral over
the frequencies `s ∈ [0, T]` of `B s = ∫ z, w z * ((t - z) * sinc (s * (t - z))) ∂μ`. -/
private theorem integral_setIntegral_Iic_polyaMeasure (hT : 0 < T) [SFinite μ]
    (hw : Integrable w μ) (hzw : Integrable (fun z ↦ z * w z) μ) (t : ℝ) :
    Integrable (fun y ↦ ∫ z in Iic (t - y), w z ∂μ) (polyaMeasure T) ∧
      IntervalIntegrable
        (fun s ↦ (1 - s / T) * ∫ z, w z * ((t - z) * sinc (s * (t - z))) ∂μ) volume 0 T ∧
      ∫ y, (∫ z in Iic (t - y), w z ∂μ) ∂polyaMeasure T =
        (polyaMeasure T).real (Iic 0) * ∫ z, w z ∂μ +
          π⁻¹ * ∫ s in 0..T, (1 - s / T) * ∫ z, w z * ((t - z) * sinc (s * (t - z))) ∂μ := by
  have := isProbabilityMeasure_polyaMeasure hT
  set ν := polyaMeasure T
  set F : ℝ × ℝ → ℝ := {p | p.1 + p.2 ≤ t}.indicator fun p ↦ w p.2
  have hF : Integrable F (ν.prod μ) := by
    have hw2 : Integrable (fun p : ℝ × ℝ ↦ w p.2) (ν.prod μ) := by
      simpa using (integrable_const (1 : ℝ)).mul_prod hw
    exact hw2.indicator (measurableSet_le (by fun_prop) measurable_const)
  have hrow (y : ℝ) : ∫ z in Iic (t - y), w z ∂μ = ∫ z, F (y, z) ∂μ := by
    rw [← integral_indicator measurableSet_Iic]
    congr 1 with z
    simp [F, indicator_apply, le_sub_iff_add_le']
  have hcol (z : ℝ) : ∫ y, F (y, z) ∂ν = w z * ν.real (Iic (t - z)) := by
    have : (fun y ↦ F (y, z)) = (Iic (t - z)).indicator fun _ ↦ w z := by
      ext y
      simp [F, indicator_apply, le_sub_iff_add_le]
    rw [this, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm]
  -- The integrand of the frequency representation, and its integrability.
  set f : ℝ → ℝ → ℝ := fun s z ↦ (1 - s / T) * (w z * ((t - z) * sinc (s * (t - z))))
  have hint : Integrable (Function.uncurry f) ((volume.restrict (uIoc 0 T)).prod μ) :=
    integrable_uncurry_one_sub_div_mul hw hzw t
  have hmarg : Integrable (fun z ↦ ∫ s in 0..T, f s z) μ := by
    have := hint.integral_prod_right
    rwa [uIoc_of_le hT.le, ← funext fun z ↦ intervalIntegral.integral_of_le hT.le] at this
  have hB : IntervalIntegrable
      (fun s ↦ (1 - s / T) * ∫ z, w z * ((t - z) * sinc (s * (t - z))) ∂μ) volume 0 T := by
    refine (intervalIntegrable_iff.2 hint.integral_prod_left).congr ?_
    exact fun s _ ↦ integral_const_mul (1 - s / T) _
  -- The distribution function of `h_T` as a cosine transform.
  have hK (z : ℝ) : w z * ν.real (Iic (t - z)) =
      ν.real (Iic 0) * w z + π⁻¹ * ∫ s in 0..T, f s z := by
    have h := measureReal_polyaMeasure_Iic_sub hT (t - z)
    have h2 : ∫ s in 0..T, f s z =
        w z * ∫ s in 0..T, (1 - s / T) * ((t - z) * sinc (s * (t - z))) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp only [f]; ring
    rw [h2]
    linear_combination w z * h
  refine ⟨by simpa only [hrow] using hF.integral_prod_left, hB, ?_⟩
  simp_rw [hrow]
  rw [integral_integral_swap (f := fun y z ↦ F (y, z)) hF]
  simp_rw [hcol, hK]
  rw [integral_add (hw.const_mul _) (hmarg.const_mul _), integral_const_mul, integral_const_mul,
    ← intervalIntegral_integral_swap hint]
  congr 2
  exact intervalIntegral.integral_congr fun s _ ↦ integral_const_mul (1 - s / T) _

/-- For `s ≠ 0`, the frequency integrand `s * B s` is the imaginary part of the transform of the
weight, rotated by the phase `-s * t`. -/
private theorem mul_integral_mul_sinc_eq_im (hw : Integrable w μ) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    s * ∫ z, w z * ((t - z) * sinc (s * (t - z))) ∂μ =
      -(cexp (↑(-(s * t)) * I) * ∫ z, cexp (s * z * I) * (w z : ℂ) ∂μ).im := by
  have hI := (integrable_cexp_mul hw s).const_mul (cexp (↑(-(s * t)) * I))
  calc s * ∫ z, w z * ((t - z) * sinc (s * (t - z))) ∂μ
      = ∫ z, w z * Real.sin (s * (t - z)) ∂μ := by
        rw [← integral_const_mul]
        congr 1 with z
        rw [← mul_mul_sinc s (t - z) hs]
        ring
    _ = ∫ z, -(cexp (↑(-(s * t)) * I) * (cexp (s * z * I) * (w z : ℂ))).im ∂μ := by
        congr 1 with z
        rw [← mul_assoc, ← Complex.exp_add,
          show ↑(-(s * t)) * I + ↑s * ↑z * I = ↑(-(s * (t - z))) * I by push_cast; ring,
          im_mul_ofReal, exp_ofReal_mul_I_im, Real.sin_neg]
        ring
    _ = -(cexp (↑(-(s * t)) * I) * ∫ z, cexp (s * z * I) * (w z : ℂ) ∂μ).im := by
        rw [integral_neg, ← integral_const_mul]
        congr 1
        exact integral_im hI

/-- The transform of the weight is Lipschitz at `0` with constant the first absolute moment. -/
private theorem norm_integral_cexp_mul_sub_le (hw : Integrable w μ)
    (hzw : Integrable (fun z ↦ z * w z) μ) (s : ℝ) :
    ‖(∫ z, cexp (s * z * I) * (w z : ℂ) ∂μ) - ((∫ z, w z ∂μ : ℝ) : ℂ)‖ ≤
      |s| * ∫ z, |z * w z| ∂μ := by
  rw [← integral_complex_ofReal, ← integral_sub (f := fun z : ℝ ↦ cexp (s * z * I) * (w z : ℂ))
    (g := fun z : ℝ ↦ (w z : ℂ)) (integrable_cexp_mul hw s) (by exact hw.ofReal),
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) (hzw.abs.const_mul _) (ae_of_all _ fun z ↦ ?_))
  calc ‖cexp (s * z * I) * (w z : ℂ) - (w z : ℂ)‖ = ‖cexp (I * ↑(s * z)) - 1‖ * |w z| := by
        rw [show (s : ℂ) * z * I = I * ↑(s * z) by push_cast; ring, ← sub_one_mul, norm_mul,
          norm_real, Real.norm_eq_abs]
    _ ≤ |s * z| * |w z| := by
        gcongr
        exact norm_exp_I_mul_ofReal_sub_one_le
    _ = |s| * |z * w z| := by rw [abs_mul, abs_mul]; ring

variable {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
/-- The transform of the constant weight `1` against `P` is the characteristic function. -/
private theorem integral_cexp_mul_one_eq_charFun (s : ℝ) :
    ∫ z, cexp (s * z * I) * (((fun _ : ℝ ↦ (1 : ℝ)) z : ℝ) : ℂ) ∂P = charFun P s := by
  simp [charFun_apply_real]

/-- If `P` and `g` have first moments and the same total mass `1`, the integrand
`t ↦ ‖charFun P t - ĝ t‖ / |t|` of Esseen's inequality is bounded by the sum of the first
absolute moments, hence integrable over every bounded interval: both transforms are Lipschitz with
value `1` at `0`. -/
theorem intervalIntegrable_norm_charFun_sub_fourierStieltjes_div (hP : Integrable id P)
    (hg1 : ∫ x, g x = 1) (hgx : Integrable fun x ↦ x * g x) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ ‖charFun P t - fourierStieltjes g t‖ / |t|) volume a b := by
  have hg : Integrable g := Integrable.of_integral_ne_zero (by rw [hg1]; exact one_ne_zero)
  set M := (∫ z, |z| ∂P) + ∫ z, |z * g z|
  have hM : 0 ≤ M := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg fun _ ↦ abs_nonneg _)
  refine (intervalIntegrable_const (c := M)).mono_fun'
    (((continuous_charFun.sub (continuous_fourierStieltjes hg)).norm.measurable.div
      continuous_abs.measurable).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hM
  change ‖‖charFun P s - fourierStieltjes g s‖ / |s|‖ ≤ M
  rw [norm_div, norm_norm, Real.norm_eq_abs, abs_abs, div_le_iff₀ (abs_pos.2 hs), mul_comm]
  have h1 := norm_integral_cexp_mul_sub_le (μ := P) (w := fun _ ↦ (1 : ℝ)) (integrable_const _)
    (by simp only [mul_one]; exact hP) s
  have h2 := norm_integral_cexp_mul_sub_le hg hgx s
  rw [integral_cexp_mul_one_eq_charFun] at h1
  rw [hg1, ← fourierStieltjes_def] at h2
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, ofReal_one] at h1
  calc ‖charFun P s - fourierStieltjes g s‖
      = ‖(charFun P s - 1) - (fourierStieltjes g s - 1)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖charFun P s - 1‖ + ‖fourierStieltjes g s - 1‖ := norm_sub_le _ _
    _ ≤ |s| * M := by
        rw [mul_add]
        exact add_le_add h1 (by simpa using h2)

omit [IsProbabilityMeasure P] in
/-- The function `t ↦ ‖charFun P t - ĝ t‖ / |t|` is even, so its integral over `[-T, T]` is twice
its integral over `[0, T]`. -/
private theorem integral_norm_charFun_sub_div_eq_two_mul
    (hint : ∀ a b, IntervalIntegrable (fun t ↦ ‖charFun P t - fourierStieltjes g t‖ / |t|)
      volume a b) (T : ℝ) :
    ∫ t in -T..T, ‖charFun P t - fourierStieltjes g t‖ / |t| =
      2 * ∫ t in 0..T, ‖charFun P t - fourierStieltjes g t‖ / |t| := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-T) 0) (hint 0 T)]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := T)
    fun t ↦ ‖charFun P t - fourierStieltjes g t‖ / |t|
  rw [neg_zero] at h
  rw [← h, two_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [abs_neg, charFun_neg, fourierStieltjes_apply_neg, ← map_sub, RCLike.norm_conj]

/-- The pointwise bound of the frequency integrand by `‖charFun P s - ĝ s‖ / |s|`, for
`s ∈ (0, T]`. -/
private theorem norm_one_sub_div_mul_sub_le (hg : Integrable g) {T s : ℝ} (hs : s ∈ Ioc 0 T)
    (t : ℝ) :
    ‖(1 - s / T) * ∫ z, 1 * ((t - z) * sinc (s * (t - z))) ∂P -
        (1 - s / T) * ∫ z, g z * ((t - z) * sinc (s * (t - z)))‖ ≤
      ‖charFun P s - fourierStieltjes g s‖ / |s| := by
  have hs0 : 0 < s := hs.1
  have kP := mul_integral_mul_sinc_eq_im (μ := P) (w := fun _ ↦ (1 : ℝ)) (integrable_const _)
    hs0.ne' t
  have kg := mul_integral_mul_sinc_eq_im hg hs0.ne' t
  rw [integral_cexp_mul_one_eq_charFun] at kP
  rw [← fourierStieltjes_def] at kg
  have h1 : |1 - s / T| ≤ 1 := by
    have : s / T ≤ 1 := (div_le_one (hs0.trans_le hs.2)).2 hs.2
    have : 0 ≤ s / T := div_nonneg hs0.le (hs0.le.trans hs.2)
    rw [abs_le]
    constructor <;> linarith
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0, le_div_iff₀ hs0,
    mul_assoc, ← abs_of_pos hs0, ← abs_mul, abs_of_pos hs0, mul_comm _ s, mul_sub, kP, kg]
  set c := cexp (↑(-(s * t)) * I)
  calc |1 - s / T| * |-(c * charFun P s).im - -(c * fourierStieltjes g s).im|
      = |1 - s / T| * |(c * (charFun P s - fourierStieltjes g s)).im| := by
        rw [mul_sub, sub_im, neg_sub_neg, abs_sub_comm (c * fourierStieltjes g s).im]
    _ ≤ 1 * ‖c * (charFun P s - fourierStieltjes g s)‖ :=
        mul_le_mul h1 (abs_im_le_norm _) (abs_nonneg _) zero_le_one
    _ = ‖charFun P s - fourierStieltjes g s‖ := by
        rw [one_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-- **The Fourier half of Esseen's inequality.** The difference `cdf P - ∫_{-∞}^{·} g` smoothed by
the Pólya law `h_T` is bounded by `π⁻¹ ∫_0^T ‖charFun P s - ĝ s‖ / s ds`. -/
private theorem abs_integral_polyaMeasure_cdf_sub_le (hP : Integrable id P) (hg : Integrable g)
    (hg1 : ∫ x, g x = 1) (hgx : Integrable fun x ↦ x * g x) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    |∫ y, (cdf P (t - y) - ∫ z in Iic (t - y), g z) ∂polyaMeasure T| ≤
      π⁻¹ * ∫ s in 0..T, ‖charFun P s - fourierStieltjes g s‖ / |s| := by
  obtain ⟨hIP, hBP, hP'⟩ := integral_setIntegral_Iic_polyaMeasure hT (μ := P)
    (w := fun _ ↦ (1 : ℝ)) (integrable_const _) (by simp only [mul_one]; exact hP) t
  obtain ⟨hIg, hBg, hg'⟩ := integral_setIntegral_Iic_polyaMeasure hT hg hgx t
  have hcdf : (fun y ↦ cdf P (t - y)) =
      fun y ↦ ∫ z in Iic (t - y), (fun _ : ℝ ↦ (1 : ℝ)) z ∂P := by
    ext y
    simp [cdf_eq_real]
  rw [integral_sub (hcdf ▸ hIP) hIg, hcdf, hP', hg', hg1,
    show ∫ z, (fun _ : ℝ ↦ (1 : ℝ)) z ∂P = 1 by simp, add_sub_add_left_eq_sub, ← mul_sub,
    ← intervalIntegral.integral_sub hBP hBg, abs_mul, abs_of_pos (inv_pos.2 pi_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 pi_pos.le)
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le hT.le
    (ae_of_all _ fun s hs ↦ norm_one_sub_div_mul_sub_le hg hs t)
    (intervalIntegrable_norm_charFun_sub_fourierStieltjes_div hP hg1 hgx 0 T)

/-- **Esseen's smoothing inequality.** Let `P` be a probability measure on `ℝ` with a first
moment, and `g` a signed density with total mass `1` (hence integrable), a first moment and
`|g| ≤ m`. For every `T > 0` and every `x`, the distance between `cdf P x` and `∫_{-∞}^x g` is at
most `π⁻¹ ∫_{-T}^{T} |charFun P t - ĝ t| / |t| dt + 24 m / (π T)`, where `ĝ` is the
Fourier–Stieltjes transform of `g`. -/
theorem abs_cdf_sub_integral_le_smoothing (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Integrable id P) (g : ℝ → ℝ) (hg1 : ∫ x, g x = 1)
    (hgx : Integrable fun x ↦ x * g x) (m : ℝ) (hm : ∀ x, |g x| ≤ m) (T : ℝ) (hT : 0 < T)
    (x : ℝ) :
    |cdf P x - ∫ y in Iic x, g y| ≤
      Real.pi⁻¹ * (∫ t in -T..T, ‖charFun P t - fourierStieltjes g t‖ / |t|) +
        24 * m / (Real.pi * T) := by
  have hg : Integrable g := Integrable.of_integral_ne_zero (by rw [hg1]; exact one_ne_zero)
  have h := abs_cdf_sub_integral_Iic_le_of_abs_integral_polyaMeasure_le P hg (ae_of_all _ hm) hT
    (abs_integral_polyaMeasure_cdf_sub_le hP hg hg1 hgx hT) x
  rw [integral_norm_charFun_sub_div_eq_two_mul
    (intervalIntegrable_norm_charFun_sub_fourierStieltjes_div hP hg1 hgx)]
  linarith

end TauCeti.Probability
