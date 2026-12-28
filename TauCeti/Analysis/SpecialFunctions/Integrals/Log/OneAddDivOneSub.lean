/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The integral of `log |(1 + t) / (1 - t)| / t` over the half-line

The function `t ↦ log |(1 + t) / (1 - t)| / t` is even and nonnegative, and has logarithmic
singularities at `t = 1` and `t = -1`. On `(0, ∞)` the measure `log |(1 + t) / (1 - t)| dt / t` is
invariant under the inversion `t ↦ t⁻¹`, so the two sides of `1` contribute equally to its total
mass, which is `π² / 2`.

By scaling, the integral of `log |(t + u) / (t - u)| / t` over any compact interval `[a, b]` with
`0 < a ≤ b` is less than `π² / 2`, uniformly in the real number `u`. This bounds the logarithm of a
quotient `p(-t) / p(t)` for a polynomial `p`, one zero at a time.

Since `Real.log` is even, the absolute value inside the logarithm is not written in the statements.

## Main statements

* `TauCeti.integral_Ioo_log_one_add_div_one_sub_div`: the integral over `(0, 1)` is `π² / 4`.
* `TauCeti.integral_Ioi_log_one_add_div_one_sub_div`: the integral over `(0, ∞)` is `π² / 2`.
* `TauCeti.integrable_log_add_div_sub_div`: for every real `u`, the function
  `log ((t + u) / (t - u)) / t` is integrable on `ℝ`.
* `TauCeti.integral_log_add_div_sub_div_lt`: for `0 < a ≤ b` and every real `u`, the integral of
  `log ((t + u) / (t - u)) / t` over `[a, b]` is less than `π² / 2`.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- The integrand `log ((1 + t) / (1 - t)) / t` is even. -/
private theorem log_one_add_div_one_sub_div_neg (t : ℝ) :
    log ((1 + -t) / (1 - -t)) / -t = log ((1 + t) / (1 - t)) / t := by
  have h : (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ := by
    rw [inv_div, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [h, log_inv, neg_div_neg_eq]

/-- The integrand `log ((1 + t) / (1 - t)) / t` is nonnegative for every real `t`. -/
theorem log_one_add_div_one_sub_div_nonneg (t : ℝ) : 0 ≤ log ((1 + t) / (1 - t)) / t := by
  wlog ht : 0 ≤ t generalizing t
  · rw [← log_one_add_div_one_sub_div_neg]
    exact this (-t) (by linarith)
  refine div_nonneg ?_ ht
  rcases eq_or_ne t 1 with rfl | h1
  · simp
  · rw [← log_abs, abs_div]
    refine log_nonneg ((one_le_div (abs_pos.2 (sub_ne_zero.2 h1.symm))).2 ?_)
    rw [abs_of_pos (by linarith : 0 < 1 + t)]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The power series of `log ((1 + t) / (1 - t)) / t` on `(0, 1)`. -/
private theorem hasSum_log_one_add_div_one_sub_div {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ 2 / (2 * (k : ℝ) + 1) * t ^ (2 * k)) (log ((1 + t) / (1 - t)) / t) := by
  have h := (hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)).div_const t
  rw [← log_div (by linarith [ht.1]) (by linarith [ht.2])] at h
  refine h.congr_fun fun k ↦ ?_
  have := ht.1.ne'
  field_simp
  ring

/-- **The integral of `log ((1 + t) / (1 - t)) / t` over `(0, 1)`** is `π² / 4`. -/
theorem integral_Ioo_log_one_add_div_one_sub_div :
    ∫ t in Ioo (0 : ℝ) 1, log ((1 + t) / (1 - t)) / t = π ^ 2 / 4 := by
  have hterm (k : ℕ) : ∫ t in Ioo (0 : ℝ) 1, 2 / (2 * (k : ℝ) + 1) * t ^ (2 * k) =
      2 * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
    have hpow : ∫ t in (0 : ℝ)..1, t ^ (2 * k) = 1 / (2 * (k : ℝ) + 1) := by simp
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, hpow]
    field_simp
  have hsum := hasSum_one_div_two_mul_add_one_sq.mul_left 2
  have hint (k : ℕ) : IntegrableOn (fun t : ℝ ↦ 2 / (2 * (k : ℝ) + 1) * t ^ (2 * k)) (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hnorm (k : ℕ) : ∫ t in Ioo (0 : ℝ) 1, ‖2 / (2 * (k : ℝ) + 1) * t ^ (2 * k)‖ =
      2 * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
    rw [← hterm]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have := ht.1
    exact norm_of_nonneg (by positivity)
  have h := hasSum_integral_of_summable_integral_norm hint
    (by simpa only [hnorm] using hsum.summable)
  simp only [hterm] at h
  rw [setIntegral_congr_fun measurableSet_Ioo
    fun t ht ↦ (hasSum_log_one_add_div_one_sub_div ht).tsum_eq.symm, h.unique hsum]
  ring

private theorem integrableOn_Ioo_log_one_add_div_one_sub_div :
    IntegrableOn (fun t : ℝ ↦ log ((1 + t) / (1 - t)) / t) (Ioo 0 1) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioo_log_one_add_div_one_sub_div]
  positivity

/-- The logarithm `log ((1 + t) / (1 - t))` is invariant under inversion, in the form used by the
reciprocal symmetry of `dt / t`. -/
private theorem log_one_add_div_one_sub_sq_div {t : ℝ} (ht : t ≠ 0) :
    log ((1 + 1 ^ 2 / t) / (1 - 1 ^ 2 / t)) = log ((1 + t) / (1 - t)) := by
  have h₁ : 1 + 1 ^ 2 / t = (1 + t) / t := by
    field_simp
    ring
  have h₂ : 1 - 1 ^ 2 / t = -((1 - t) / t) := by
    field_simp
    ring
  rw [h₁, h₂, div_neg, div_div_div_cancel_right₀ ht, log_neg_eq_log]

private theorem ae_log_one_add_div_one_sub_sq_div :
    ∀ᵐ t ∂multHaar.restrict (Ioi 1),
      log ((1 + 1 ^ 2 / t) / (1 - 1 ^ 2 / t)) = log ((1 + t) / (1 - t)) :=
  ae_restrict_of_forall_mem measurableSet_Ioi
    fun _ ht ↦ log_one_add_div_one_sub_sq_div (one_pos.trans ht).ne'

/-- The integrand against `dt / t`, cut off to `(0, 1)`, as an integrand against `dt`. -/
private theorem inv_smul_indicator_log_one_add_div_one_sub :
    (fun t : ℝ ↦ t⁻¹ • (Ioo 0 1).indicator (fun t ↦ log ((1 + t) / (1 - t))) t) =
      (Ioo 0 1).indicator fun t ↦ log ((1 + t) / (1 - t)) / t := by
  ext t
  by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht, div_eq_inv_mul]

private theorem integrable_multHaar_log_one_add_div_one_sub :
    Integrable (fun t : ℝ ↦ log ((1 + t) / (1 - t))) multHaar := by
  have hlow : IntegrableOn (fun t : ℝ ↦ log ((1 + t) / (1 - t))) (Ioo 0 1) multHaar := by
    rw [← integrable_indicator_iff measurableSet_Ioo, integrable_multHaar_iff,
      inv_smul_indicator_log_one_add_div_one_sub]
    exact (integrableOn_Ioo_log_one_add_div_one_sub_div.integrable_indicator
      measurableSet_Ioo).integrableOn
  exact (integrable_multHaar_iff_of_sq_div ae_log_one_add_div_one_sub_sq_div).2
    ((((measurePreserving_sq_div_multHaar_restrict_Ioi one_pos).integrable_comp_emb
      (measurableEmbedding_divLeft₀ (by simp))).2 hlow).congr ae_log_one_add_div_one_sub_sq_div)

/-- The function `log ((1 + t) / (1 - t)) / t` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_log_one_add_div_one_sub_div :
    IntegrableOn (fun t : ℝ ↦ log ((1 + t) / (1 - t)) / t) (Ioi 0) := by
  simpa only [smul_eq_mul, ← div_eq_inv_mul] using
    integrable_multHaar_iff.1 integrable_multHaar_log_one_add_div_one_sub

/-- **The integral of `log |(1 + t) / (1 - t)| / t` over `(0, ∞)`** is `π² / 2`. -/
theorem integral_Ioi_log_one_add_div_one_sub_div :
    ∫ t in Ioi (0 : ℝ), log ((1 + t) / (1 - t)) / t = π ^ 2 / 2 := by
  have hlow : ∫ t in Ioo (0 : ℝ) 1, log ((1 + t) / (1 - t)) ∂multHaar = π ^ 2 / 4 := by
    rw [← integral_indicator measurableSet_Ioo, integral_multHaar_eq_setIntegral,
      inv_smul_indicator_log_one_add_div_one_sub, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right Ioo_subset_Ioi_self, integral_Ioo_log_one_add_div_one_sub_div]
  have hhigh : ∫ t in Ioi (1 : ℝ), log ((1 + t) / (1 - t)) ∂multHaar = π ^ 2 / 4 := by
    rw [← hlow, ← (measurePreserving_sq_div_multHaar_restrict_Ioi one_pos).integral_comp
      (measurableEmbedding_divLeft₀ (by simp))]
    exact (integral_congr_ae ae_log_one_add_div_one_sub_sq_div).symm
  have h := integral_multHaar_eq_two_smul_of_sq_div
    (f := fun t ↦ log ((1 + t) / (1 - t))) one_pos ae_log_one_add_div_one_sub_sq_div
  simp only [integral_multHaar_eq_setIntegral, smul_eq_mul, ← div_eq_inv_mul] at h
  rw [h, hhigh, nsmul_eq_mul]
  push_cast
  ring

/-- The integral of `log |(1 + t) / (1 - t)| / t` over a compact interval in `(0, ∞)` is less than
the integral over `(0, ∞)`. -/
private theorem integral_log_one_add_div_one_sub_div_lt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, log ((1 + t) / (1 - t)) / t < π ^ 2 / 2 := by
  have hsub : Ioc a b ⊆ Ioi 0 := fun t ht ↦ ha.trans ht.1
  -- The part of the integral over `(0, min a 1)` is positive.
  set c := min a 1
  have hc0 : 0 < c := lt_min ha one_pos
  have hI := integrableOn_Ioi_log_one_add_div_one_sub_div
  have hcsub : Ioo 0 c ⊆ Ioi 0 := fun t ht ↦ ht.1
  have hpos : 0 < ∫ t in Ioo 0 c, log ((1 + t) / (1 - t)) / t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo
        fun t _ ↦ log_one_add_div_one_sub_div_nonneg t) (hI.mono_set hcsub)).2 ?_
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 0 c) fun t ht ↦ ⟨?_, ht⟩)
    · simpa using hc0
    · have ht1 : t < 1 := ht.2.trans_le (min_le_right _ _)
      have ht0 := ht.1
      exact (div_pos (log_pos ((one_lt_div (by linarith)).2 (by linarith))) ht0).ne'
  have hdisj : Disjoint (Ioo 0 c) (Ioc a b) :=
    disjoint_left.2 fun t ht ht' ↦ (ht.2.trans_le (min_le_left _ _)).not_gt ht'.1
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ t in Ioc a b, log ((1 + t) / (1 - t)) / t
      < (∫ t in Ioo 0 c, log ((1 + t) / (1 - t)) / t) +
        ∫ t in Ioc a b, log ((1 + t) / (1 - t)) / t := lt_add_of_pos_left _ hpos
    _ = ∫ t in Ioo 0 c ∪ Ioc a b, log ((1 + t) / (1 - t)) / t :=
        (setIntegral_union hdisj measurableSet_Ioc (hI.mono_set hcsub) (hI.mono_set hsub)).symm
    _ ≤ ∫ t in Ioi 0, log ((1 + t) / (1 - t)) / t :=
        setIntegral_mono_set hI (ae_restrict_of_forall_mem measurableSet_Ioi
          fun t _ ↦ log_one_add_div_one_sub_div_nonneg t)
          (Filter.Eventually.of_forall (union_subset hcsub hsub))
    _ = π ^ 2 / 2 := integral_Ioi_log_one_add_div_one_sub_div

/-- The integrand for `u ≠ 0` is a rescaling of the one for `u = 1`. -/
private theorem log_add_div_sub_div_eq {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    log ((t + u) / (t - u)) / t = u⁻¹ * (log ((1 + t / u) / (1 - t / u)) / (t / u)) := by
  have h₁ : 1 + t / u = (t + u) / u := by rw [one_add_div hu, add_comm]
  have h₂ : 1 - t / u = -((t - u) / u) := by rw [one_sub_div hu, ← neg_sub t u, neg_div]
  rw [h₁, h₂, div_neg, div_div_div_cancel_right₀ hu, log_neg_eq_log]
  field_simp

/-- For every real `u`, the function `log |(t + u) / (t - u)| / t` is integrable on `ℝ`. -/
theorem integrable_log_add_div_sub_div (u : ℝ) :
    Integrable fun t : ℝ ↦ log ((t + u) / (t - u)) / t := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hIoi := integrableOn_Ioi_log_one_add_div_one_sub_div
  have hIic : IntegrableOn (fun t : ℝ ↦ log ((1 + t) / (1 - t)) / t) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    simpa only [Function.comp_def, log_one_add_div_one_sub_div_neg, neg_preimage, neg_Ioi, neg_zero]
      using ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hIoi
  have h : Integrable fun t : ℝ ↦ log ((1 + t) / (1 - t)) / t := by
    simpa only [Iic_union_Ioi, integrableOn_univ] using hIic.union hIoi
  simpa only [log_add_div_sub_div_eq hu] using (h.comp_div hu).const_mul u⁻¹

/-- For `0 < a ≤ b` and every real `u`, the integral of `log |(t + u) / (t - u)| / t` over `[a, b]`
is less than `π² / 2`. -/
theorem integral_log_add_div_sub_div_lt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (u : ℝ) :
    ∫ t in a..b, log ((t + u) / (t - u)) / t < π ^ 2 / 2 := by
  have hpi : 0 < π ^ 2 / 2 := by positivity
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using hpi
  simp only [log_add_div_sub_div_eq hu]
  rw [intervalIntegral.integral_const_mul]
  rcases hu.lt_or_gt with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hneg.le)
      (intervalIntegral.integral_nonneg_of_forall hab
        fun t ↦ log_one_add_div_one_sub_div_nonneg (t / u))).trans_lt hpi
  · rw [intervalIntegral.integral_comp_div (fun t ↦ log ((1 + t) / (1 - t)) / t) hu, smul_eq_mul,
      inv_mul_cancel_left₀ hu]
    exact integral_log_one_add_div_one_sub_div_lt (by positivity) (by gcongr)

end TauCeti
