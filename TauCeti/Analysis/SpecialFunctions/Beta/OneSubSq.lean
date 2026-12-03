/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals against the weight `(1 − t²)^s` on `[0, 1]`

For a complex exponent `s` with `Re s > −1` the weight `(1 − t²)^s` is integrable on `[0, 1]`,
and its moments are Beta integrals:

`∫₀¹ (1 − t²)^s t^m dt = Γ((m + 1)/2) Γ(s + 1) / (2 Γ((m + 1)/2 + s + 1))`.

These are the integrals behind Poisson's integrals for Bessel-type functions (with
`s = ν − 1/2`), which are computed by integrating a power series term by term.

## Main results

* `intervalIntegral.integral_zero_one_eq_integral_mul_comp_sq`,
  `intervalIntegral.integral_zero_one_eq_integral_sin_smul_comp_cos`: the substitutions `x = t²`
  and `t = cos θ` on `[0, 1]`, for any function to a complex normed space.
* `Complex.intervalIntegrable_one_sub_sq_cpow`: integrability of `(1 − t²)^s` on `[0, 1]`.
* `Complex.integral_one_sub_sq_cpow_mul_pow`, `Complex.integral_one_sub_sq_cpow_mul_pow_odd`:
  the moments, through `Complex.betaIntegral`.
* `Complex.hasSum_integral_one_sub_sq_cpow_mul`: term-by-term integration against the weight of
  an absolutely convergent power series on `[0, 1]`.
* `Complex.integral_one_sub_sq_cpow_mul_eq_integral_sin`: the trigonometric form
  `∫₀¹ (1 − t²)^s f(t) dt = ∫₀^{π/2} f(cos θ) (sin θ)^{2s+1} dθ`.

Adapted from `DLMF/Struve/Poisson.lean` in lean-DLMF (<https://github.com/bjbraams/lean-DLMF>),
where the weight is `(1 − t²)^{ν−1/2}`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Nat Real Interval

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The substitution `x = t²` on `[0, 1]`: `∫₀¹ g(x) dx = ∫₀¹ 2t g(t²) dt`. -/
theorem integral_zero_one_eq_integral_mul_comp_sq (g : ℝ → E) :
    ∫ x in (0 : ℝ)..1, g x = ∫ t in (0 : ℝ)..1, (2 * t) • g (t ^ 2) := by
  rw [integral_of_le zero_le_one, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  have himg : (fun t : ℝ => t ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨√x, ⟨Real.sqrt_pos.2 h0, ?_⟩, Real.sq_sqrt h0.le⟩
      rw [Real.sqrt_lt' one_pos]
      simpa using h1
  have h := integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ => t ^ 2)
    (f' := fun t => 2 * t) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun t _ => by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun a ha b hb hab => by
      simp only at hab
      nlinarith [ha.1, hb.1, sq_nonneg (a - b), sq_nonneg (a + b)]) g
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 2 * t)]

/-- The substitution `t = cos θ` on `[0, 1]`: `∫₀¹ g(t) dt = ∫₀^{π/2} sin θ g(cos θ) dθ`. -/
theorem integral_zero_one_eq_integral_sin_smul_comp_cos (g : ℝ → E) :
    ∫ t in (0 : ℝ)..1, g t = ∫ θ in (0 : ℝ)..π / 2, Real.sin θ • g (Real.cos θ) := by
  rw [integral_of_le zero_le_one, integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  have himg : Real.cos '' Ioo 0 (π / 2) = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩, ?_⟩
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1.le h0
    · rintro ⟨h0, h1⟩
      exact ⟨Real.arccos x, ⟨Real.arccos_pos.2 h1, Real.arccos_lt_pi_div_two.2 h0⟩,
        Real.cos_arccos (by linarith) h1.le⟩
  have h := integral_image_eq_integral_abs_deriv_smul (f := Real.cos)
    (f' := fun t => -Real.sin t) (s := Ioo (0 : ℝ) (π / 2)) measurableSet_Ioo
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (Real.injOn_cos.mono fun t (ht : t ∈ Ioo (0 : ℝ) (π / 2)) =>
      (⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ : t ∈ Icc 0 π)) g
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  simp only [abs_neg, abs_of_pos hs]

end intervalIntegral

namespace Complex

/-- For `Re s > −1` the weight `(1 − t²)^s` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_one_sub_sq_cpow {s : ℂ} (hs : -1 < s.re) :
    IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ s) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ s) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_cpow' (a := 1) (b := 0) hs).comp_sub_left 1
  have h2 : ContinuousOn (fun t : ℝ => ((1 + t : ℝ) : ℂ) ^ s) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    refine ContinuousAt.continuousWithinAt ?_
    have hmem : ((1 + t : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by linarith [ht.1])
    exact (continuous_ofReal.comp (continuous_const.add continuous_id)).continuousAt.cpow
      continuousAt_const hmem
  refine (h1.mul_continuousOn h2).congr_uIoo fun t ht => ?_
  rw [uIoo_of_le zero_le_one] at ht
  simp only
  rw [← ofReal_mul_cpow (by linarith [ht.2])]
  push_cast
  ring_nf

/-- For `t > 0` and every complex `w`, `t (t²)^w = t^{2w+1}`. -/
theorem ofReal_mul_ofReal_sq_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ w = (t : ℂ) ^ (2 * w + 1) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [sq, ofReal_mul, ofReal_mul_cpow ht.le, cpow_add _ _ ht0, cpow_one, two_mul,
    cpow_add _ _ ht0]
  ring

/-- The moments of the weight `(1 − t²)^s` on `[0, 1]`, for `Re s > −1`:
`∫₀¹ (1 − t²)^s t^m dt = Γ((m + 1)/2) Γ(s + 1) / (2 Γ((m + 1)/2 + s + 1))`. -/
theorem integral_one_sub_sq_cpow_mul_pow {s : ℂ} (hs : -1 < s.re) (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ m =
      Gamma ((m + 1) / 2) * Gamma (s + 1) / (2 * Gamma ((m + 1) / 2 + (s + 1))) := by
  have hu : 0 < ((m + 1) / 2 : ℂ).re := by
    simp only [div_ofNat_re, add_re, natCast_re, one_re]
    positivity
  have hv : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hG : Gamma ((m + 1) / 2 + (s + 1)) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re] at hu hv ⊢; linarith)
  rw [Gamma_mul_Gamma_eq_betaIntegral hu hv, mul_comm (2 : ℂ), ← div_div,
    mul_div_cancel_left₀ _ hG, betaIntegral,
    intervalIntegral.integral_zero_one_eq_integral_mul_comp_sq
      (fun x : ℝ => (x : ℂ) ^ ((m + 1) / 2 - 1 : ℂ) * (1 - (x : ℂ)) ^ (s + 1 - 1)),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_
  have hw : (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ ((m + 1) / 2 - 1 : ℂ) = (t : ℂ) ^ m := by
    rw [ofReal_mul_ofReal_sq_cpow ht.1, show 2 * (((m : ℂ) + 1) / 2 - 1) + 1 = m by ring,
      cpow_natCast]
  rw [← hw, add_sub_cancel_right, real_smul]
  push_cast
  ring

/-- The odd moments of the weight `(1 − t²)^s` on `[0, 1]`, for `Re s > −1`:
`∫₀¹ (1 − t²)^s t^{2k+1} dt = k! Γ(s + 1) / (2 Γ(k + s + 2))`. -/
theorem integral_one_sub_sq_cpow_mul_pow_odd {s : ℂ} (hs : -1 < s.re) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ (2 * k + 1) =
      k ! * Gamma (s + 1) / (2 * Gamma (k + s + 2)) := by
  rw [integral_one_sub_sq_cpow_mul_pow hs, show (((2 * k + 1 : ℕ) : ℂ) + 1) / 2 = k + 1 by
    push_cast; ring, Gamma_nat_eq_factorial, show (k : ℂ) + 1 + (s + 1) = k + s + 2 by ring]

/-- Term-by-term integration against the weight `(1 − t²)^s`, `Re s > −1`: if
`f(t) = ∑ₖ cₖ t^{pₖ}` on `[0, 1]` (an unconditional sum, so that `∑ₖ ‖cₖ‖ < ∞`), then
`∫₀¹ (1 − t²)^s f(t) dt = ∑ₖ cₖ ∫₀¹ (1 − t²)^s t^{pₖ} dt`. -/
theorem hasSum_integral_one_sub_sq_cpow_mul {s : ℂ} (hs : -1 < s.re) {c : ℕ → ℂ}
    (p : ℕ → ℕ) {f : ℝ → ℂ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun k => c k * (t : ℂ) ^ p k) (f t)) :
    HasSum (fun k => c k * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ p k)
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * f t) := by
  have hw := intervalIntegrable_one_sub_sq_cpow hs
  have hc : Summable fun k => ‖c k‖ :=
    summable_norm_iff.2 (by simpa using (hf 1 ⟨zero_le_one, le_rfl⟩).summable)
  have hmem : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact ⟨ht.1.le, ht.2⟩
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k t => ‖(1 - (t : ℂ) ^ 2) ^ s‖ * ‖c k‖) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
  · have hp : Continuous fun t : ℝ => (t : ℂ) ^ p k := by fun_prop
    exact ((hw.mul_continuousOn hp.continuousOn).const_mul (c k)).def'.aestronglyMeasurable
  · refine Eventually.of_forall fun t ht => ?_
    have ht' := hmem t ht
    rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht'.1]
    have hle : t ^ p k ≤ 1 := pow_le_one₀ ht'.1 ht'.2
    have h0 := norm_nonneg ((1 - (t : ℂ) ^ 2) ^ s)
    have h1 := norm_nonneg (c k)
    nlinarith [mul_nonneg h0 h1]
  · exact Eventually.of_forall fun t _ => hc.mul_left _
  · simp_rw [tsum_mul_left]
    exact hw.norm.mul_const _
  · refine Eventually.of_forall fun t ht => ?_
    refine ((hf t (hmem t ht)).mul_left ((1 - (t : ℂ) ^ 2) ^ s)).congr_fun fun k => ?_
    ring

/-- The trigonometric form of an integral against the weight `(1 − t²)^s` (the substitution
`t = cos θ`): `∫₀¹ (1 − t²)^s f(t) dt = ∫₀^{π/2} f(cos θ) (sin θ)^{2s+1} dθ`. -/
theorem integral_one_sub_sq_cpow_mul_eq_integral_sin (s : ℂ) (f : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * f t =
      ∫ θ in (0 : ℝ)..π / 2, f (Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * s + 1) := by
  rw [intervalIntegral.integral_zero_one_eq_integral_sin_smul_comp_cos]
  refine intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun θ hθ => ?_
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have h1 : 1 - ((Real.cos θ : ℝ) : ℂ) ^ 2 = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
    rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ] ]
    push_cast
    ring
  rw [h1, real_smul, ← ofReal_mul_ofReal_sq_cpow hsin]
  ring

end Complex
