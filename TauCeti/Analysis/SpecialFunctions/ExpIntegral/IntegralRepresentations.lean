/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ei
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Integrals expressed through the exponential integrals

The integrals DLMF 6.7.1–6.7.8, whose values are given by the exponential integrals `E₁`, `Ei` and
`Ein`.

DLMF 6.7.1 and 6.7.3–6.7.6 are integrals over a half-line of an exponential times a rational
function with simple poles. They all come from the single antiderivative

`d/dt (−e^{ab} E₁(a (t + b))) = e^{−at}/(t + b)`,

valid while `a (t + b)` stays in `slitPlane`, and from `E₁(a (t + b)) → 0` as `t → ∞`, which holds
for `Re a ≥ 0`, `a ≠ 0`. For `Re a > 0` the integral converges absolutely; for `Re a = 0`, the
oscillatory case, it is the limit of the integrals over `[x, R]` as `R → ∞`. The denominators
`a² + t²` are reduced to this case by partial fractions.

## Main results

* `TauCeti.tendsto_integral_exp_neg_mul_div_add` and `TauCeti.integral_exp_neg_mul_div_add`:
  `∫ₓ^∞ e^{−at}/(t + b) dt = e^{ab} E₁(a (x + b))`, as an improper integral for `Re a ≥ 0` and as
  an absolutely convergent one for `Re a > 0`.
* `TauCeti.integral_exp_neg_ofReal_mul_div_add` and
  `TauCeti.tendsto_integral_exp_ofReal_mul_I_div_add_mul_I`: the two integrals of DLMF 6.7.1.
* `TauCeti.integral_exp_neg_mul_div_sq_add_sq` and
  `TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_sq`: the integrals over `(x, ∞)` of
  `e^{−ct}/(a² + t²)` and `t e^{−ct}/(a² + t²)` for `Re c ≥ 0`.
* `TauCeti.integral_exp_mul_I_div_sq_add_sq`,
  `TauCeti.tendsto_integral_mul_exp_mul_I_div_sq_add_sq`,
  `TauCeti.integral_exp_neg_div_sq_add_sq` and `TauCeti.integral_mul_exp_neg_div_sq_add_sq`: their
  cases `c = −i` and `c = 1`, DLMF 6.7.3–6.7.6.
* `TauCeti.Real.exp_mul_integral_exp_neg_mul_div_one_sub`: DLMF 6.7.2,
  `eˣ ∫₀^α e^{−xt}/(1 − t) dt = Ei(x) − Ei((1 − α) x)`.
* `TauCeti.integral_exp_neg_mul_mul_sin_mul_div` and
  `TauCeti.integral_exp_neg_mul_mul_one_sub_cos_mul_div`: DLMF 6.7.7–6.7.8 for real parameters,
  through `Ein(a + ib)`, with the forms `TauCeti.integral_cexp_neg_mul_mul_sin_mul_div` and
  `TauCeti.integral_cexp_neg_mul_mul_one_sub_cos_mul_div` for complex ones.

## References

* NIST *Digital Library of Mathematical Functions*, §6.7(i), <https://dlmf.nist.gov/6.7>.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace TauCeti

/-! ### An exponential divided by a linear function -/

/-- `E₁(a (t + b)) → 0` as `t → ∞`, for `Re a ≥ 0` and `a ≠ 0`. -/
theorem tendsto_expIntegralE_one_mul_add {a : ℂ} (ha0 : a ≠ 0) (ha : 0 ≤ a.re) (b : ℂ) :
    Tendsto (fun t : ℝ ↦ expIntegralE 1 (a * (t + b))) atTop (𝓝 0) := by
  have hre (t : ℝ) : (a * (t + b)).re = a.re * t + (a * b).re := by simp [mul_add]
  have him (t : ℝ) : (a * (t + b)).im = a.im * t + (a * b).im := by simp [mul_add]
  rcases ha.eq_or_lt with h0 | hpos
  · -- `Re (a (t + b))` is constant and `|Im (a (t + b))| → ∞`
    have him0 : a.im ≠ 0 := fun h ↦ ha0 (Complex.ext h0.symm h)
    have hlim : Tendsto (fun t : ℝ ↦ |(a * (t + b)).im|) atTop atTop := by
      simp only [him]
      rcases him0.lt_or_gt with h | h
      · exact tendsto_abs_atBot_atTop.comp
          (tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atTop_of_neg h))
      · exact tendsto_abs_atTop_atTop.comp
          (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop h))
    refine squeeze_zero_norm' ?_ (hlim.const_div_atTop (Real.exp (-(a * b).re)))
    filter_upwards [hlim.eventually_gt_atTop 0] with t ht
    simpa [hre, ← h0] using norm_expIntegralE_one_le_exp_div_abs_im (abs_pos.1 ht)
  · -- `Re (a (t + b)) → ∞`
    have hlim : Tendsto (fun t : ℝ ↦ (a * (t + b)).re) atTop atTop := by
      simp only [hre]
      exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hpos)
    refine squeeze_zero_norm' ?_ hlim.inv_tendsto_atTop
    filter_upwards [hlim.eventually_gt_atTop 0] with t ht
    exact (norm_expIntegralE_one_le ht.le).trans
      (inv_anti₀ ht (Complex.re_le_norm _))

/-- `−e^{ab} E₁(a (t + b))` is an antiderivative of `e^{−at}/(t + b)`. -/
theorem hasDerivAt_neg_exp_mul_expIntegralE_one_mul_add {a b : ℂ} {t : ℝ}
    (h : a * (t + b) ∈ slitPlane) :
    HasDerivAt (fun t : ℝ ↦ -(cexp (a * b) * expIntegralE 1 (a * (t + b))))
      (cexp (-(a * t)) / (t + b)) t := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero h)
  have htb : (t : ℂ) + b ≠ 0 := right_ne_zero_of_mul (slitPlane_ne_zero h)
  have hlin : HasDerivAt (fun t : ℝ ↦ a * ((t : ℂ) + b)) a t := by
    simpa using (((hasDerivAt_id (t : ℂ)).add_const b).const_mul a).comp_ofReal
  refine (((hasDerivAt_expIntegralE_one h).comp t hlin).const_mul (cexp (a * b))).neg.congr_deriv ?_
  have he : cexp (-(a * t)) = cexp (a * b) * cexp (-(a * (t + b))) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [he]
  field_simp

/-- `e^{−at}/(t + b)` is continuous on `[x, ∞)` when `a (t + b)` stays in `slitPlane` there. -/
private theorem continuousOn_exp_neg_mul_div_add {a b : ℂ} {x : ℝ}
    (h : ∀ t : ℝ, x ≤ t → a * (t + b) ∈ slitPlane) :
    ContinuousOn (fun t : ℝ ↦ cexp (-(a * t)) / (t + b)) (Ici x) :=
  ContinuousOn.div (by fun_prop) (by fun_prop)
    fun t ht ↦ right_ne_zero_of_mul (slitPlane_ne_zero (h t ht))

/-- `e^{−at}/(t + b)` is integrable on `[x, R]` when `a (t + b)` stays in `slitPlane` for
`t ≥ x`. -/
private theorem intervalIntegrable_exp_neg_mul_div_add {a b : ℂ} {x R : ℝ}
    (h : ∀ t : ℝ, x ≤ t → a * (t + b) ∈ slitPlane) (hR : x ≤ R) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (-(a * t)) / (t + b)) volume x R :=
  ((continuousOn_exp_neg_mul_div_add h).mono
    ((uIcc_of_le hR).trans_subset Icc_subset_Ici_self)).intervalIntegrable

/-- `∫ₓ^∞ e^{−at}/(t + b) dt = e^{ab} E₁(a (x + b))` for `Re a ≥ 0`, as the limit of the integrals
over `[x, R]`, when `a (t + b)` stays in `slitPlane` for `t ≥ x`. For `Re a > 0` see also
`TauCeti.integral_exp_neg_mul_div_add`. -/
theorem tendsto_integral_exp_neg_mul_div_add {a b : ℂ} {x : ℝ} (ha : 0 ≤ a.re)
    (h : ∀ t : ℝ, x ≤ t → a * (t + b) ∈ slitPlane) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, cexp (-(a * t)) / (t + b)) atTop
      (𝓝 (cexp (a * b) * expIntegralE 1 (a * (x + b)))) := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero (h x le_rfl))
  have hlim := ((tendsto_expIntegralE_one_mul_add ha0 ha b).const_mul (cexp (a * b))).const_sub
    (cexp (a * b) * expIntegralE 1 (a * (x + b)))
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop x] with R hR
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_neg_exp_mul_expIntegralE_one_mul_add
      (h t ((uIcc_of_le hR).le ht).1)) (intervalIntegrable_exp_neg_mul_div_add h hR)]
  ring

/-- For `Re a > 0`, `e^{−at}/(t + b)` is integrable on `(x, ∞)` when `a (t + b)` stays in
`slitPlane` for `t ≥ x`. -/
theorem integrableOn_exp_neg_mul_div_add {a b : ℂ} {x : ℝ} (ha : 0 < a.re)
    (h : ∀ t : ℝ, x ≤ t → a * (t + b) ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(a * t)) / (t + b)) (Ioi x) := by
  refine (((continuousOn_exp_neg_mul_div_add h).locallyIntegrableOn
    measurableSet_Ici).integrableOn_of_isBigO_atTop (g := fun t ↦ Real.exp (-a.re * t)) ?_
    ⟨Ioi 0, Ioi_mem_atTop 0, integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0⟩).mono_set
    Ioi_subset_Ici_self
  have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ) + b)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp
      ((tendsto_add_const_cobounded b).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ))
  have hexp : (fun t : ℝ ↦ cexp (-(a * t))) =O[atTop] fun t ↦ Real.exp (-a.re * t) :=
    .of_bound 1 (.of_forall fun t ↦ by simp [Complex.norm_exp])
  simpa [div_eq_mul_inv] using hexp.mul (hinv.isBigO_one ℝ)

/-- `∫ₓ^∞ e^{−at}/(t + b) dt = e^{ab} E₁(a (x + b))` for `Re a > 0`, when `a (t + b)` stays in
`slitPlane` for `t ≥ x`. -/
theorem integral_exp_neg_mul_div_add {a b : ℂ} {x : ℝ} (ha : 0 < a.re)
    (h : ∀ t : ℝ, x ≤ t → a * (t + b) ∈ slitPlane) :
    ∫ t in Ioi x, cexp (-(a * t)) / (t + b) = cexp (a * b) * expIntegralE 1 (a * (x + b)) :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi x (integrableOn_exp_neg_mul_div_add ha h) tendsto_id)
    (tendsto_integral_exp_neg_mul_div_add ha.le h)

/-- **DLMF 6.7.1**, first integral: `∫₀^∞ e^{−at}/(t + b) dt = e^{ab} E₁(ab)` for `a > 0` and
`b ∈ slitPlane`. DLMF states it for `b > 0`. -/
theorem integral_exp_neg_ofReal_mul_div_add {a : ℝ} (ha : 0 < a) {b : ℂ} (hb : b ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) / (t + b) = cexp (a * b) * expIntegralE 1 (a * b) := by
  have h (t : ℝ) (ht : 0 ≤ t) : (a : ℂ) * (t + b) ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hb ⊢
    simp only [re_ofReal_mul, im_ofReal_mul, add_re, add_im, ofReal_re, ofReal_im, zero_add]
    exact hb.imp (fun hb ↦ by positivity) fun hb ↦ mul_ne_zero ha.ne' hb
  simpa using integral_exp_neg_mul_div_add (x := 0) (by simpa using ha) h

/-- **DLMF 6.7.1**, second integral: `∫₀^∞ e^{iat}/(t + ib) dt = e^{ab} E₁(ab)` for `a > 0`, as the
limit of the integrals over `[0, R]`. DLMF states it for `b > 0`; the condition on `b` says that
`t + ib` does not meet the negative imaginary axis for `t ≥ 0`. -/
theorem tendsto_integral_exp_ofReal_mul_I_div_add_mul_I {a : ℝ} (ha : 0 < a) {b : ℂ}
    (hb : 0 < b.re ∨ b.im < 0) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, cexp (a * t * I) / (t + b * I)) atTop
      (𝓝 (cexp (a * b) * expIntegralE 1 (a * b))) := by
  have h (t : ℝ) (ht : 0 ≤ t) : -(a * I) * (t + b * I) ∈ slitPlane := by
    have hre : (-(a * I) * (t + b * I)).re = a * b.re := by simp
    have him : (-(a * I) * (t + b * I)).im = a * (b.im - t) := by simp; ring
    rw [mem_slitPlane_iff, hre, him]
    exact hb.imp (fun hb ↦ by positivity)
      fun hb ↦ mul_ne_zero ha.ne' (by linarith : b.im - t < 0).ne
  have hab : -(a * I) * (b * I) = a * b := by linear_combination (-(a : ℂ) * b) * I_sq
  have hlim := tendsto_integral_exp_neg_mul_div_add (x := 0) (by simp) h
  rw [ofReal_zero, zero_add, hab] at hlim
  refine hlim.congr fun R ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
  ring_nf

/-! ### Denominators `a² + t²` -/

/-- `a² + t² = (t + ia)(t − ia)`. -/
private theorem sq_add_sq_eq_mul (a t : ℂ) : a ^ 2 + t ^ 2 = (t + a * I) * (t - a * I) := by
  linear_combination a ^ 2 * I_sq

section PartialFractions

variable {a c : ℂ} {x : ℝ}

/-- The partial fractions of `t e/(a² + t²)`. -/
private theorem mul_div_sq_add_sq_eq {t : ℂ} (h₁ : t + a * I ≠ 0) (h₂ : t - a * I ≠ 0) (e : ℂ) :
    t * e / (a ^ 2 + t ^ 2) = (e / (t + a * I) + e / (t - a * I)) / 2 := by
  rw [sq_add_sq_eq_mul]
  field_simp
  ring

/-- For `Re c ≥ 0`, `e^{−ct}/(a² + t²)` is integrable on `(x, ∞)` when `a² + t²` has no zero for
`t ≥ x`. -/
theorem integrableOn_exp_neg_mul_div_sq_add_sq (hc : 0 ≤ c.re)
    (h : ∀ t : ℝ, x ≤ t → a ^ 2 + (t : ℂ) ^ 2 ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(c * t)) / (a ^ 2 + (t : ℂ) ^ 2)) (Ioi x) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ cexp (-(c * t)) / (a ^ 2 + (t : ℂ) ^ 2)) (Ici x) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) h
  refine ((hcont.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    (g := fun t ↦ t ^ (-2 : ℝ)) ?_ ⟨Ioi 1, Ioi_mem_atTop 1,
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos⟩).mono_set Ioi_subset_Ici_self
  -- for `t ≥ 2 ‖a‖` the denominator is at least `t²/2` and the numerator at most `1`
  refine .of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (2 * ‖a‖), eventually_gt_atTop 0] with t hta ht
  have hden : t ^ 2 / 2 ≤ ‖a ^ 2 + (t : ℂ) ^ 2‖ := by
    have h₁ := norm_sub_le_norm_add ((t : ℂ) ^ 2) (a ^ 2)
    rw [norm_pow, norm_pow, norm_real, Real.norm_of_nonneg ht.le, add_comm ((t : ℂ) ^ 2)] at h₁
    nlinarith [norm_nonneg a]
  have hnum : ‖cexp (-(c * t))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonneg hc ht.le
  rw [norm_div, Real.rpow_neg ht.le, Real.rpow_two, norm_inv, norm_pow, Real.norm_of_nonneg ht.le]
  calc ‖cexp (-(c * t))‖ / ‖a ^ 2 + (t : ℂ) ^ 2‖ ≤ 1 / (t ^ 2 / 2) := by gcongr
    _ = 2 * (t ^ 2)⁻¹ := by field_simp

/-- `∫ₓ^∞ e^{−ct}/(a² + t²) dt = (e^{−iac} E₁(c (x − ia)) − e^{iac} E₁(c (x + ia)))/(2ia)` for
`Re c ≥ 0` and `a ≠ 0`, when `c (t ± ia)` stay in `slitPlane` for `t ≥ x`. -/
theorem integral_exp_neg_mul_div_sq_add_sq (hc : 0 ≤ c.re) (ha : a ≠ 0)
    (h₁ : ∀ t : ℝ, x ≤ t → c * (t + a * I) ∈ slitPlane)
    (h₂ : ∀ t : ℝ, x ≤ t → c * (t - a * I) ∈ slitPlane) :
    ∫ t in Ioi x, cexp (-(c * t)) / (a ^ 2 + (t : ℂ) ^ 2) =
      (cexp (-(c * (a * I))) * expIntegralE 1 (c * (x - a * I)) -
        cexp (c * (a * I)) * expIntegralE 1 (c * (x + a * I))) / (2 * a * I) := by
  have hne₁ (t : ℝ) (ht : x ≤ t) := right_ne_zero_of_mul (slitPlane_ne_zero (h₁ t ht))
  have hne₂ (t : ℝ) (ht : x ≤ t) := right_ne_zero_of_mul (slitPlane_ne_zero (h₂ t ht))
  have hint := integrableOn_exp_neg_mul_div_sq_add_sq (a := a) (x := x) hc fun t ht ↦ by
    rw [sq_add_sq_eq_mul]
    exact mul_ne_zero (hne₁ t ht) (hne₂ t ht)
  simp only [sub_eq_add_neg _ (a * I)] at h₂ hne₂ ⊢
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi x hint tendsto_id) ?_
  have hlim := ((tendsto_integral_exp_neg_mul_div_add hc h₂).sub
    (tendsto_integral_exp_neg_mul_div_add hc h₁)).div_const (2 * a * I)
  rw [mul_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop x] with R hR
  rw [← intervalIntegral.integral_sub (intervalIntegrable_exp_neg_mul_div_add h₂ hR)
    (intervalIntegrable_exp_neg_mul_div_add h₁ hR), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : x ≤ t := ((uIcc_of_le hR).le ht).1
  have h₁' := hne₁ t ht'
  have h₂' := hne₂ t ht'
  rw [sq_add_sq_eq_mul, sub_eq_add_neg _ (a * I)]
  field_simp [I_ne_zero]
  ring

/-- `∫ₓ^∞ t e^{−ct}/(a² + t²) dt = (e^{iac} E₁(c (x + ia)) + e^{−iac} E₁(c (x − ia)))/2` for
`Re c ≥ 0`, as the limit of the integrals over `[x, R]`, when `c (t ± ia)` stay in `slitPlane` for
`t ≥ x`. -/
theorem tendsto_integral_mul_exp_neg_mul_div_sq_add_sq (hc : 0 ≤ c.re)
    (h₁ : ∀ t : ℝ, x ≤ t → c * (t + a * I) ∈ slitPlane)
    (h₂ : ∀ t : ℝ, x ≤ t → c * (t - a * I) ∈ slitPlane) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, t * cexp (-(c * t)) / (a ^ 2 + (t : ℂ) ^ 2)) atTop
      (𝓝 ((cexp (c * (a * I)) * expIntegralE 1 (c * (x + a * I)) +
        cexp (-(c * (a * I))) * expIntegralE 1 (c * (x - a * I))) / 2)) := by
  have h₂' : ∀ t : ℝ, x ≤ t → c * (t + -(a * I)) ∈ slitPlane := h₂
  have hlim := ((tendsto_integral_exp_neg_mul_div_add hc h₁).add
    (tendsto_integral_exp_neg_mul_div_add hc h₂')).div_const 2
  rw [mul_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop x] with R hR
  rw [← intervalIntegral.integral_add (intervalIntegrable_exp_neg_mul_div_add h₁ hR)
    (intervalIntegrable_exp_neg_mul_div_add h₂' hR), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : x ≤ t := ((uIcc_of_le hR).le ht).1
  exact (mul_div_sq_add_sq_eq (right_ne_zero_of_mul (slitPlane_ne_zero (h₁ t ht')))
    (right_ne_zero_of_mul (slitPlane_ne_zero (h₂ t ht'))) _).symm

/-- For `Re c > 0`, `t e^{−ct}/(a² + t²)` is integrable on `(x, ∞)` when `c (t ± ia)` stay in
`slitPlane` for `t ≥ x`. -/
theorem integrableOn_mul_exp_neg_mul_div_sq_add_sq (hc : 0 < c.re)
    (h₁ : ∀ t : ℝ, x ≤ t → c * (t + a * I) ∈ slitPlane)
    (h₂ : ∀ t : ℝ, x ≤ t → c * (t - a * I) ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ t * cexp (-(c * t)) / (a ^ 2 + (t : ℂ) ^ 2)) (Ioi x) := by
  have hint : IntegrableOn (fun t : ℝ ↦
      (cexp (-(c * t)) / (t + a * I) + cexp (-(c * t)) / (t - a * I)) / 2) (Ioi x) :=
    ((integrableOn_exp_neg_mul_div_add hc h₁).add
      (integrableOn_exp_neg_mul_div_add (b := -(a * I)) hc h₂)).div_const 2
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  exact (mul_div_sq_add_sq_eq (right_ne_zero_of_mul (slitPlane_ne_zero (h₁ t (le_of_lt ht))))
    (right_ne_zero_of_mul (slitPlane_ne_zero (h₂ t (le_of_lt ht)))) _).symm

end PartialFractions

section Oscillatory

variable {a : ℂ} {x : ℝ}

/-- `−i (t ± ia)` lies off the real axis for `t > |Im a|`. -/
private theorem neg_I_mul_mem_slitPlane (hx : |a.im| < x) (t : ℝ) (ht : x ≤ t) :
    -I * (t + a * I) ∈ slitPlane ∧ -I * (t - a * I) ∈ slitPlane := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
  have him₁ : (-I * (t + a * I)).im = a.im - t := by simp; ring
  have him₂ : (-I * (t - a * I)).im = -a.im - t := by simp; ring
  exact ⟨mem_slitPlane_iff.2 (Or.inr (him₁ ▸ (by linarith : a.im - t < 0).ne)),
    mem_slitPlane_iff.2 (Or.inr (him₂ ▸ (by linarith : -a.im - t < 0).ne))⟩

/-- **DLMF 6.7.3**: `∫ₓ^∞ e^{it}/(a² + t²) dt = (i/(2a)) (e^a E₁(a − ix) − e^{−a} E₁(−a − ix))`
for `a ≠ 0` and `x > |Im a|`. DLMF states it for `a, x > 0`. The integral converges absolutely
(`TauCeti.integrableOn_exp_neg_mul_div_sq_add_sq` at `c = −i`). -/
theorem integral_exp_mul_I_div_sq_add_sq (ha : a ≠ 0) (hx : |a.im| < x) :
    ∫ t in Ioi x, cexp (t * I) / (a ^ 2 + (t : ℂ) ^ 2) =
      I / (2 * a) * (cexp a * expIntegralE 1 (a - I * x) -
        cexp (-a) * expIntegralE 1 (-a - I * x)) := by
  have h := integral_exp_neg_mul_div_sq_add_sq (c := -I) (by simp) ha
    (fun t ht ↦ (neg_I_mul_mem_slitPlane hx t ht).1) fun t ht ↦ (neg_I_mul_mem_slitPlane hx t ht).2
  have e₀ : -I * (a * I) = a := by linear_combination (-a) * I_sq
  have e₁ : -I * (x - a * I) = -a - I * x := by linear_combination a * I_sq
  have e₂ : -I * (x + a * I) = a - I * x := by linear_combination (-a) * I_sq
  simp only [e₀, e₁, e₂, neg_mul, neg_neg, mul_comm I ((_ : ℝ) : ℂ)] at h ⊢
  rw [h]
  field_simp
  linear_combination (cexp (-a) * expIntegralE 1 (-a - x * I) -
    cexp a * expIntegralE 1 (a - x * I)) * I_sq

/-- **DLMF 6.7.4**: `∫ₓ^∞ t e^{it}/(a² + t²) dt = (e^a E₁(a − ix) + e^{−a} E₁(−a − ix))/2` for
`x > |Im a|`, as the limit of the integrals over `[x, R]`. DLMF states it for `a, x > 0`. -/
theorem tendsto_integral_mul_exp_mul_I_div_sq_add_sq (hx : |a.im| < x) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, t * cexp (t * I) / (a ^ 2 + (t : ℂ) ^ 2)) atTop
      (𝓝 ((cexp a * expIntegralE 1 (a - I * x) +
        cexp (-a) * expIntegralE 1 (-a - I * x)) / 2)) := by
  have h := tendsto_integral_mul_exp_neg_mul_div_sq_add_sq (c := -I) (by simp)
    (fun t ht ↦ (neg_I_mul_mem_slitPlane hx t ht).1) fun t ht ↦ (neg_I_mul_mem_slitPlane hx t ht).2
  have e₀ : -I * (a * I) = a := by linear_combination (-a) * I_sq
  have e₁ : -I * (x - a * I) = -a - I * x := by linear_combination a * I_sq
  have e₂ : -I * (x + a * I) = a - I * x := by linear_combination (-a) * I_sq
  simpa only [e₀, e₁, e₂, neg_mul, neg_neg, mul_comm I ((_ : ℝ) : ℂ)] using h

end Oscillatory

section Decaying

variable {a : ℂ} {x : ℝ}

/-- `t ± ia` lies in `slitPlane` for `t ≥ x` when `Re a ≠ 0` or `x > |Im a|`. -/
private theorem one_mul_mem_slitPlane (h : a.re ≠ 0 ∨ |a.im| < x) (t : ℝ) (ht : x ≤ t) :
    1 * (t + a * I) ∈ slitPlane ∧ 1 * (t - a * I) ∈ slitPlane := by
  simp only [one_mul, mem_slitPlane_iff, add_re, sub_re, add_im, sub_im, ofReal_re, ofReal_im,
    mul_I_re, mul_I_im, zero_add, zero_sub, neg_ne_zero, sub_neg_eq_add]
  rcases h with h | h
  · exact ⟨Or.inr h, Or.inr h⟩
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 h
    exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩

/-- **DLMF 6.7.5**:
`∫ₓ^∞ e^{−t}/(a² + t²) dt = −(1/(2ai)) (e^{ia} E₁(x + ia) − e^{−ia} E₁(x − ia))` for `a ≠ 0`, when
`Re a ≠ 0` or `x > |Im a|`. DLMF states it for `a > 0` and real `x`. -/
theorem integral_exp_neg_div_sq_add_sq (ha : a ≠ 0) (h : a.re ≠ 0 ∨ |a.im| < x) :
    ∫ t in Ioi x, cexp (-t) / (a ^ 2 + (t : ℂ) ^ 2) =
      -(1 / (2 * a * I)) * (cexp (I * a) * expIntegralE 1 (x + I * a) -
        cexp (-(I * a)) * expIntegralE 1 (x - I * a)) := by
  have h := integral_exp_neg_mul_div_sq_add_sq (c := 1) (by simp) ha
    (fun t ht ↦ (one_mul_mem_slitPlane h t ht).1) fun t ht ↦ (one_mul_mem_slitPlane h t ht).2
  simp only [one_mul, mul_comm a I] at h
  rw [h]
  ring

/-- **DLMF 6.7.6**:
`∫ₓ^∞ t e^{−t}/(a² + t²) dt = (e^{ia} E₁(x + ia) + e^{−ia} E₁(x − ia))/2`, when `Re a ≠ 0` or
`x > |Im a|`. DLMF states it for `a > 0` and real `x`. -/
theorem integral_mul_exp_neg_div_sq_add_sq (h : a.re ≠ 0 ∨ |a.im| < x) :
    ∫ t in Ioi x, t * cexp (-t) / (a ^ 2 + (t : ℂ) ^ 2) =
      (cexp (I * a) * expIntegralE 1 (x + I * a) +
        cexp (-(I * a)) * expIntegralE 1 (x - I * a)) / 2 := by
  have h₁ (t : ℝ) (ht : x ≤ t) := (one_mul_mem_slitPlane h t ht).1
  have h₂ (t : ℝ) (ht : x ≤ t) := (one_mul_mem_slitPlane h t ht).2
  have hint := integrableOn_mul_exp_neg_mul_div_sq_add_sq (c := 1) (by simp) h₁ h₂
  have hlim := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi x hint tendsto_id)
    (tendsto_integral_mul_exp_neg_mul_div_sq_add_sq (c := 1) (by simp) h₁ h₂)
  simpa only [one_mul, mul_comm a I] using hlim

end Decaying

/-! ### Integrals over a bounded interval -/

/-- **DLMF 6.7.2**: `eˣ ∫₀^α e^{−xt}/(1 − t) dt = Ei(x) − Ei((1 − α) x)` for `x ≠ 0` and `α < 1`.
DLMF states it for `x > 0` and `0 ≤ α < 1`. -/
theorem Real.exp_mul_integral_exp_neg_mul_div_one_sub {x α : ℝ} (hx : x ≠ 0) (hα : α < 1) :
    Real.exp x * ∫ t in (0 : ℝ)..α, Real.exp (-(x * t)) / (1 - t) =
      expIntegralEi x - expIntegralEi ((1 - α) * x) := by
  have hne (t : ℝ) (ht : t ∈ uIcc 0 α) : 1 - t ≠ 0 := by
    have := ht.2.trans_lt (max_lt one_pos hα)
    linarith
  have hderiv (t : ℝ) (ht : t ∈ uIcc 0 α) :
      HasDerivAt (fun t ↦ -expIntegralEi ((1 - t) * x))
        (Real.exp x * (Real.exp (-(x * t)) / (1 - t))) t := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * x) (-1 * x) t :=
      ((hasDerivAt_id t).const_sub 1).mul_const x
    refine ((hasDerivAt_expIntegralEi (mul_ne_zero (hne t ht) hx)).comp t hlin).neg.congr_deriv ?_
    have he : Real.exp ((1 - t) * x) = Real.exp x * Real.exp (-(x * t)) := by
      rw [← Real.exp_add]
      ring_nf
    have := hne t ht
    rw [he]
    field_simp
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp only [sub_zero, one_mul]
    ring
  · exact (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) hne)).intervalIntegrable

/-- `e^{−(a + ib)t} = e^{−at} e^{−ibt}`. -/
private theorem exp_neg_add_mul_I_mul (a b t : ℂ) :
    cexp (-((a + b * I) * t)) = cexp (-(a * t)) * cexp (-(b * t) * I) := by
  rw [← Complex.exp_add]
  ring_nf

/-- `e^{−(a − ib)t} = e^{−at} e^{ibt}`. -/
private theorem exp_neg_sub_mul_I_mul (a b t : ℂ) :
    cexp (-((a - b * I) * t)) = cexp (-(a * t)) * cexp (b * t * I) := by
  rw [← Complex.exp_add]
  ring_nf

/-- **DLMF 6.7.7** for complex `a` and `b`:
`∫₀¹ e^{−at} sin(bt)/t dt = (Ein(a + ib) − Ein(a − ib))/(2i)`. -/
theorem integral_cexp_neg_mul_mul_sin_mul_div (a b : ℂ) :
    ∫ t in (0 : ℝ)..1, cexp (-(a * t)) * Complex.sin (b * t) / t =
      (expIntegralEin (a + b * I) - expIntegralEin (a - b * I)) / (2 * I) := by
  have hEin : (expIntegralEin (a + b * I) - expIntegralEin (a - b * I)) / (2 * I) =
      -I / 2 * expIntegralEin (a + b * I) + I / 2 * expIntegralEin (a - b * I) := by
    rw [mul_comm 2 I, ← div_div, div_I]
    ring
  rw [hEin, ← integral_add_expIntegralEin]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [exp_neg_add_mul_I_mul, exp_neg_sub_mul_I_mul]
  linear_combination cexp (-(a * t)) / (2 * t) * Complex.two_sin (b * t)

/-- **DLMF 6.7.7**: `∫₀¹ e^{−at} sin(bt)/t dt = Im Ein(a + ib)` for real `a` and `b`. -/
theorem integral_exp_neg_mul_mul_sin_mul_div (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, Real.exp (-(a * t)) * Real.sin (b * t) / t =
      (expIntegralEin (a + b * I)).im := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.im_eq_sub_conj, ← expIntegralEin_conj]
  simpa [← sub_eq_add_neg] using integral_cexp_neg_mul_mul_sin_mul_div a b

/-- **DLMF 6.7.8** for complex `a` and `b`:
`∫₀¹ e^{−at} (1 − cos(bt))/t dt = (Ein(a + ib) + Ein(a − ib))/2 − Ein(a)`. -/
theorem integral_cexp_neg_mul_mul_one_sub_cos_mul_div (a b : ℂ) :
    ∫ t in (0 : ℝ)..1, cexp (-(a * t)) * (1 - Complex.cos (b * t)) / t =
      (expIntegralEin (a + b * I) + expIntegralEin (a - b * I)) / 2 - expIntegralEin a := by
  have hint (w : ℂ) := (intervalIntegrable_one_sub_exp_neg_mul_div w).const_mul 2⁻¹
  have hEin : (expIntegralEin (a + b * I) + expIntegralEin (a - b * I)) / 2 =
      2⁻¹ * expIntegralEin (a + b * I) + 2⁻¹ * expIntegralEin (a - b * I) := by ring
  rw [hEin, ← integral_add_expIntegralEin, expIntegralEin_def a,
    ← intervalIntegral.integral_sub ((hint _).add (hint _))
      (intervalIntegrable_one_sub_exp_neg_mul_div a)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [exp_neg_add_mul_I_mul, exp_neg_sub_mul_I_mul]
  linear_combination -(cexp (-(a * t)) / (2 * t)) * Complex.two_cos (b * t)

/-- **DLMF 6.7.8**: `∫₀¹ e^{−at} (1 − cos(bt))/t dt = Re Ein(a + ib) − Ein(a)` for real `a` and
`b`. -/
theorem integral_exp_neg_mul_mul_one_sub_cos_mul_div (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, Real.exp (-(a * t)) * (1 - Real.cos (b * t)) / t =
      (expIntegralEin (a + b * I)).re - (expIntegralEin a).re := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sub, Complex.re_eq_add_conj,
    ← expIntegralEin_conj, ofReal_re_expIntegralEin]
  simpa [← sub_eq_add_neg] using integral_cexp_neg_mul_mul_one_sub_cos_mul_div a b

end TauCeti
