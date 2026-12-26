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
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The integral of `log |(1 + t) / (1 - t)| / t` over the half-line

The function `t ↦ log |(1 + t) / (1 - t)| / t` is nonnegative on `(0, ∞)` and has a logarithmic
singularity at `t = 1`. The measure `log |(1 + t) / (1 - t)| dt / t` is invariant under the
inversion `t ↦ t⁻¹`, so the two sides of `1` contribute equally to its total mass, which is
`π² / 2`.

By scaling, the integral of `log |(t + u) / (t - u)| / t` over any interval contained in `(0, ∞)`
is less than `π² / 2`, uniformly in `u ≥ 0`. This bounds the logarithm of a quotient
`p(-t) / p(t)` for a polynomial `p`, one zero at a time.

Since `Real.log` is even, the absolute value inside the logarithm is not written in the statements.

## Main statements

* `TauCeti.integral_Ioo_log_one_add_div_one_sub_div`: the integral over `(0, 1)` is `π² / 4`.
* `TauCeti.integral_Ioi_log_one_add_div_one_sub_div`: the integral over `(0, ∞)` is `π² / 2`.
* `TauCeti.integral_log_add_div_sub_div_lt`: for `0 < a ≤ b` and `0 ≤ u`, the integral of
  `log ((t + u) / (t - u)) / t` over `[a, b]` is less than `π² / 2`.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- The integrand `log ((1 + t) / (1 - t)) / t` is nonnegative for `t > 0`, also for `t ≥ 1`. -/
theorem log_one_add_div_one_sub_div_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ log ((1 + t) / (1 - t)) / t := by
  refine div_nonneg ?_ ht.le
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
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    push_cast
    field_simp
    simp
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

/-- The integrand is invariant under inversion. -/
private theorem abs_deriv_inv_smul_log_one_add_div_one_sub_div {t : ℝ} (ht : 0 < t) :
    |-(t ^ 2)⁻¹| • (log ((1 + t⁻¹) / (1 - t⁻¹)) / t⁻¹) = log ((1 + t) / (1 - t)) / t := by
  have h : (1 + t⁻¹) / (1 - t⁻¹) = -((1 + t) / (1 - t)) := by
    rw [← mul_div_mul_right (1 + t⁻¹) (1 - t⁻¹) ht.ne', add_mul, sub_mul, inv_mul_cancel₀ ht.ne',
      one_mul, add_comm t 1, ← neg_sub 1 t, div_neg]
  rw [h, log_neg_eq_log, abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

private theorem hasDerivWithinAt_inv_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) (Ioo 0 1) t :=
  (hasDerivAt_inv ht.1.ne').hasDerivWithinAt

private theorem image_inv_Ioo_zero_one : (fun s : ℝ ↦ s⁻¹) '' Ioo 0 1 = Ioi 1 := by
  rw [image_inv_eq_inv, inv_Ioo_0_left one_pos, inv_one]

private theorem integrableOn_Ioi_one_log_one_add_div_one_sub_div :
    IntegrableOn (fun t : ℝ ↦ log ((1 + t) / (1 - t)) / t) (Ioi 1) := by
  rw [← image_inv_Ioo_zero_one, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun _ ↦ hasDerivWithinAt_inv_Ioo) inv_injective.injOn]
  exact integrableOn_Ioo_log_one_add_div_one_sub_div.congr_fun
    (fun t ht ↦ (abs_deriv_inv_smul_log_one_add_div_one_sub_div ht.1).symm) measurableSet_Ioo

private theorem integral_Ioi_one_log_one_add_div_one_sub_div :
    ∫ t in Ioi (1 : ℝ), log ((1 + t) / (1 - t)) / t = π ^ 2 / 4 := by
  rw [← image_inv_Ioo_zero_one, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ ↦ hasDerivWithinAt_inv_Ioo) inv_injective.injOn,
    ← integral_Ioo_log_one_add_div_one_sub_div]
  exact setIntegral_congr_fun measurableSet_Ioo
    fun t ht ↦ abs_deriv_inv_smul_log_one_add_div_one_sub_div ht.1

/-- The function `log ((1 + t) / (1 - t)) / t` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_log_one_add_div_one_sub_div :
    IntegrableOn (fun t : ℝ ↦ log ((1 + t) / (1 - t)) / t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union, integrableOn_Ioc_iff_integrableOn_Ioo]
  exact ⟨integrableOn_Ioo_log_one_add_div_one_sub_div,
    integrableOn_Ioi_one_log_one_add_div_one_sub_div⟩

/-- **The integral of `log |(1 + t) / (1 - t)| / t` over `(0, ∞)`** is `π² / 2`. -/
theorem integral_Ioi_log_one_add_div_one_sub_div :
    ∫ t in Ioi (0 : ℝ), log ((1 + t) / (1 - t)) / t = π ^ 2 / 2 := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi ((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2
      integrableOn_Ioo_log_one_add_div_one_sub_div)
    integrableOn_Ioi_one_log_one_add_div_one_sub_div, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_log_one_add_div_one_sub_div, integral_Ioi_one_log_one_add_div_one_sub_div]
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
        fun t ht ↦ log_one_add_div_one_sub_div_nonneg ht.1) (hI.mono_set hcsub)).2 ?_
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
          fun t ht ↦ log_one_add_div_one_sub_div_nonneg ht)
          (Filter.Eventually.of_forall (union_subset hcsub hsub))
    _ = π ^ 2 / 2 := integral_Ioi_log_one_add_div_one_sub_div

/-- For `0 < a ≤ b` and `0 ≤ u`, the integral of `log |(t + u) / (t - u)| / t` over `[a, b]` is less
than `π² / 2`. -/
theorem integral_log_add_div_sub_div_lt {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hu : 0 ≤ u) :
    ∫ t in a..b, log ((t + u) / (t - u)) / t < π ^ 2 / 2 := by
  rcases hu.eq_or_lt with rfl | hu
  · have h (t : ℝ) : log ((t + 0) / (t - 0)) / t = 0 := by
      rcases eq_or_ne t 0 with rfl | ht <;> simp [*]
    simp only [h, intervalIntegral.integral_zero]
    positivity
  have h (t : ℝ) : log ((t + u) / (t - u)) / t =
      u⁻¹ * (log ((1 + t / u) / (1 - t / u)) / (t / u)) := by
    rw [one_add_div hu.ne', one_sub_div hu.ne', div_div_div_cancel_right₀ hu.ne', add_comm u t,
      ← neg_sub t u, div_neg, log_neg_eq_log]
    field_simp
  simp only [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t ↦ log ((1 + t) / (1 - t)) / t) hu.ne', smul_eq_mul,
    inv_mul_cancel_left₀ hu.ne']
  exact integral_log_one_add_div_one_sub_div_lt (by positivity) (by gcongr)

end TauCeti
