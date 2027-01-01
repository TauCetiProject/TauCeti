/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.HasLaw
public import TauCeti.Data.Real.Truncation

import TauCeti.Probability.Cdf
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Distributions.Pareto.PDF
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Elementary theory of the Pareto distribution

This file completes the elementary API for Mathlib's Pareto measure.  For positive threshold
`t` and shape `r`, it proves the exact real-power moment criterion and formula, then derives the
mean, variance, and the matching non-integrability statements at the sharp thresholds.  It also
computes the cdf and the exact domain of exponential integrability.

The common calculation is

`∫ x, x ^ q ∂paretoMeasure t r = r * t ^ q / (r - q)` for `q < r`.

Here `^` on a real exponent is `Real.rpow`.  The density is supported on `[t, ∞)`, where all
bases are positive, so Mathlib's improper-integral criterion for real powers applies directly.

## Main results

* `TauCeti.Probability.integrable_paretoMeasure_iff` and
  `TauCeti.Probability.integral_paretoMeasure_eq` transfer integrability and integration to the
  real density.
* `TauCeti.Probability.integrable_rpow_paretoMeasure_iff` and
  `TauCeti.Probability.integral_rpow_paretoMeasure` give the sharp moment criterion and value;
  `TauCeti.Probability.lintegral_ofReal_rpow_paretoMeasure_lt_top_iff` is the criterion for the
  moments as integrals in `ℝ≥0∞`.
* `TauCeti.Probability.integrable_pow_paretoMeasure_iff` and
  `TauCeti.Probability.integral_pow_paretoMeasure` specialize the criterion and value to natural
  powers, and `TauCeti.Probability.lintegral_ofReal_pow_paretoMeasure_lt_top_iff` specializes the
  criterion for the moments in `ℝ≥0∞`.
* `TauCeti.Probability.integral_id_paretoMeasure` and
  `TauCeti.Probability.variance_id_paretoMeasure` compute the mean and variance.
* `TauCeti.Probability.integral_truncate_paretoMeasure_one` computes the truncated means at shape
  `1`, where the mean is infinite.
* `TauCeti.Probability.integrable_sq_paretoMeasure_iff` gives the sharp second-moment
  threshold.
* `TauCeti.Probability.cdf_paretoMeasure_eq` computes the cdf, and
  `TauCeti.Probability.measureReal_paretoMeasure_Ioi`,
  `TauCeti.Probability.measureReal_paretoMeasure_Ici` and
  `TauCeti.Probability.measureReal_paretoMeasure_lt_abs` the tails; the upper tail is a power law
  (`TauCeti.Probability.tendsto_rpow_mul_paretoMeasure_real_Ioi`).
* `TauCeti.Probability.measureReal_paretoMeasure_floor_eq` computes the atoms of the integer part.
* `TauCeti.Probability.integrableExpSet_id_paretoMeasure` identifies the exponential-moment
  domain as `Set.Iic 0`.
* `ProbabilityTheory.HasLaw.integrable_rpow_paretoMeasure_iff`,
  `ProbabilityTheory.HasLaw.integral_rpow_paretoMeasure`,
  `ProbabilityTheory.HasLaw.integrable_pow_paretoMeasure_iff`,
  `ProbabilityTheory.HasLaw.integral_pow_paretoMeasure`,
  `ProbabilityTheory.HasLaw.integrable_sq_paretoMeasure_iff`,
  `ProbabilityTheory.HasLaw.integrable_paretoMeasure_iff`,
  `ProbabilityTheory.HasLaw.integral_paretoMeasure`,
  `ProbabilityTheory.HasLaw.integral_truncate_paretoMeasure_one`,
  `ProbabilityTheory.HasLaw.variance_paretoMeasure`,
  `ProbabilityTheory.HasLaw.integrable_exp_mul_paretoMeasure_iff`, and
  `ProbabilityTheory.HasLaw.integrableExpSet_paretoMeasure` transfer these results to Pareto
  random variables.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  Chapter 20.
* `Mathlib.Probability.Distributions.Pareto`, whose density normalization is reused here.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

namespace TauCeti.Probability

variable {t r q : ℝ}

/-- The Pareto law presented by its real-valued density. -/
theorem paretoMeasure_eq_withDensity_ofReal (t r : ℝ) :
    paretoMeasure t r = volume.withDensity fun x => ENNReal.ofReal (paretoPDFReal t r x) :=
  (rfl)

/-- Every singleton has zero Pareto measure, for every threshold and shape. -/
instance nullSingletonClass_paretoMeasure (t r : ℝ) : NullSingletonClass (paretoMeasure t r) := by
  rw [paretoMeasure_eq_withDensity_ofReal]
  infer_instance

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against a Pareto law with nonnegative
threshold and shape exactly when its density-weighted version is Lebesgue integrable. -/
theorem integrable_paretoMeasure_iff (ht : 0 ≤ t) (hr : 0 ≤ r) {g : ℝ → E} :
    Integrable g (paretoMeasure t r) ↔ Integrable fun x => paretoPDFReal t r x • g x := by
  rw [paretoMeasure_eq_withDensity_ofReal]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_paretoPDFReal t r).aemeasurable (ae_of_all _ (paretoPDFReal_nonneg ht hr))

/-- **Integral transfer.** An integral against a Pareto law with nonnegative threshold and shape
is the density-weighted Lebesgue integral. -/
theorem integral_paretoMeasure_eq (ht : 0 ≤ t) (hr : 0 ≤ r) (g : ℝ → E) :
    ∫ x, g x ∂paretoMeasure t r = ∫ x, paretoPDFReal t r x • g x := by
  rw [paretoMeasure_eq_withDensity_ofReal]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_paretoPDFReal t r).aemeasurable (ae_of_all _ (paretoPDFReal_nonneg ht hr)) g

end Transfer

/-- The Pareto density times `x ^ q` is, on the support, the constant `r * t ^ r` times the
single real power `x ^ (q - r - 1)`, and vanishes off the support. -/
private theorem paretoPDFReal_mul_rpow (ht : 0 < t) (q x : ℝ) :
    paretoPDFReal t r x * x ^ q =
      Set.indicator (Set.Ici t) (fun y => r * t ^ r * y ^ (q - r - 1)) x := by
  rw [paretoPDFReal]
  by_cases hx : t ≤ x
  · have hx0 : 0 < x := ht.trans_le hx
    have hexponent : -(r + 1) + q = q - r - 1 := by ring
    simp only [Set.indicator_apply, Set.mem_Ici, hx, ite_true]
    rw [mul_assoc, ← Real.rpow_add hx0, hexponent]
  · simp [hx]

/-- A Pareto law is carried by the half-line `[t, ∞)` above its threshold. -/
theorem ae_paretoMeasure_mem_Ici (t r : ℝ) :
    ∀ᵐ x : ℝ ∂paretoMeasure t r, t ≤ x := by
  rw [paretoMeasure, ae_withDensity_iff (TauCeti.Probability.measurable_paretoPDF t r)]
  filter_upwards with x
  intro hpdf
  by_contra htx
  apply hpdf
  exact paretoPDF_of_lt (lt_of_not_ge htx)

/-- A real power is integrable under a nondegenerate Pareto law exactly below the shape
parameter. -/
@[simp]
theorem integrable_rpow_paretoMeasure_iff (ht : 0 < t) (hr : 0 < r) (q : ℝ) :
    Integrable (fun x : ℝ => x ^ q) (paretoMeasure t r) ↔ q < r := by
  rw [integrable_paretoMeasure_iff ht.le hr.le]
  simp only [smul_eq_mul]
  have hfun : (fun x : ℝ => paretoPDFReal t r x * x ^ q) =
      Set.indicator (Set.Ici t) (fun y => r * t ^ r * y ^ (q - r - 1)) :=
    funext fun x => paretoPDFReal_mul_rpow ht q x
  rw [hfun, integrable_indicator_iff measurableSet_Ici]
  rw [integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
  have hc : IsUnit (r * t ^ r) := isUnit_iff_ne_zero.mpr <|
    mul_ne_zero hr.ne' (Real.rpow_pos_of_pos ht _).ne'
  have hconst :
      IntegrableOn (fun x : ℝ => (r * t ^ r) * x ^ (q - r - 1)) (Ioi t) ↔
        IntegrableOn (fun x : ℝ => x ^ (q - r - 1)) (Ioi t) := by
    simpa only [IntegrableOn] using
      (integrable_const_mul_iff (μ := volume.restrict (Ioi t)) hc
        (fun x : ℝ => x ^ (q - r - 1)))
  rw [hconst, integrableOn_Ioi_rpow_iff ht]
  constructor <;> intro h <;> linarith

/-- A real-power moment of a nondegenerate Pareto law, as an integral in `ℝ≥0∞`, is finite exactly
below the shape parameter. -/
@[simp]
theorem lintegral_ofReal_rpow_paretoMeasure_lt_top_iff (ht : 0 < t) (hr : 0 < r) (q : ℝ) :
    ∫⁻ x, ENNReal.ofReal x ^ q ∂paretoMeasure t r < ∞ ↔ q < r := by
  have hpos : ∀ᵐ x ∂paretoMeasure t r, 0 < x :=
    (ae_paretoMeasure_mem_Ici t r).mono fun x hx ↦ ht.trans_le hx
  rw [← integrable_rpow_paretoMeasure_iff ht hr q, ← lintegral_ofReal_ne_top_iff_integrable
    (by fun_prop) (hpos.mono fun x hx ↦ Real.rpow_nonneg hx.le q), lt_top_iff_ne_top,
    lintegral_congr_ae (hpos.mono fun x hx ↦ ENNReal.ofReal_rpow_of_pos hx)]

/-- The `q`-th real-power moment of a Pareto law is `r * t ^ q / (r - q)` below the
shape parameter. -/
theorem integral_rpow_paretoMeasure (ht : 0 < t) (hr : 0 < r) (hq : q < r) :
    ∫ x : ℝ, x ^ q ∂paretoMeasure t r = r * t ^ q / (r - q) := by
  rw [integral_paretoMeasure_eq ht.le hr.le]
  simp only [smul_eq_mul]
  have hfun : (fun x : ℝ => paretoPDFReal t r x * x ^ q) =
      Set.indicator (Set.Ici t) (fun y => r * t ^ r * y ^ (q - r - 1)) :=
    funext fun x => paretoPDFReal_mul_rpow ht q x
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht]
  have hexponent : q - r - 1 + 1 = q - r := by ring
  rw [hexponent]
  have hpow : t ^ r * t ^ (q - r) = t ^ q := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [← hpow]
  have hqr_ne : q - r ≠ 0 := by linarith
  have hrq_ne : r - q ≠ 0 := by linarith
  field_simp [hqr_ne, hrq_ne]
  ring

/-- A natural power is integrable under a nondegenerate Pareto law exactly when its exponent is
below the shape parameter. -/
@[simp]
theorem integrable_pow_paretoMeasure_iff (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (paretoMeasure t r) ↔ (n : ℝ) < r := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_paretoMeasure_iff ht hr (n : ℝ)

/-- A natural-power moment of a nondegenerate Pareto law, as an integral in `ℝ≥0∞`, is finite
exactly when its exponent is below the shape parameter. -/
@[simp]
theorem lintegral_ofReal_pow_paretoMeasure_lt_top_iff (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal x ^ n ∂paretoMeasure t r < ∞ ↔ (n : ℝ) < r := by
  simpa only [ENNReal.rpow_natCast] using
    lintegral_ofReal_rpow_paretoMeasure_lt_top_iff ht hr (n : ℝ)

/-- The `n`-th natural moment of a Pareto law below the shape parameter. -/
theorem integral_pow_paretoMeasure (ht : 0 < t) {n : ℕ} (hn : (n : ℝ) < r) :
    ∫ x : ℝ, x ^ n ∂paretoMeasure t r = r * t ^ n / (r - n) := by
  have hr : 0 < r := (Nat.cast_nonneg n).trans_lt hn
  simpa only [Real.rpow_natCast] using
    integral_rpow_paretoMeasure (q := (n : ℝ)) ht hr hn

/-- The mean of a Pareto law is `r * t / (r - 1)` when `1 < r`. -/
theorem integral_id_paretoMeasure (ht : 0 < t) (hr : 1 < r) :
    ∫ x : ℝ, x ∂paretoMeasure t r = r * t / (r - 1) := by
  simpa [Real.rpow_one] using integral_rpow_paretoMeasure ht (by linarith) hr

/-- The identity is integrable under a Pareto law exactly when the shape exceeds `1`. -/
@[simp]
theorem integrable_id_paretoMeasure_iff (ht : 0 < t) (hr : 0 < r) :
    Integrable id (paretoMeasure t r) ↔ 1 < r := by
  have hid_rpow : (id : ℝ → ℝ) = fun x => x ^ (1 : ℝ) := by
    funext x
    simp only [id_eq, Real.rpow_one]
  rw [hid_rpow, integrable_rpow_paretoMeasure_iff ht hr]

/-- At or below shape `1`, a nondegenerate Pareto law has no finite mean. -/
theorem not_integrable_id_paretoMeasure (ht : 0 < t) (hr : 0 < r) (h : r ≤ 1) :
    ¬ Integrable id (paretoMeasure t r) := by
  rw [integrable_id_paretoMeasure_iff ht hr]
  exact not_lt.mpr h

/-- The truncated mean `E[X; |X| ≤ c]` of a Pareto variable of threshold `t` and shape `1` is
`t log (c / t)` for `c ≥ t`. For `t > 0` such a variable has no finite mean. At the threshold
`t = 0` the measure is zero, and so is the right-hand side. -/
theorem integral_truncate_paretoMeasure_one (ht : 0 ≤ t) {c : ℝ} (hc : t ≤ c) :
    ∫ x, truncate c x ∂paretoMeasure t 1 = t * log (c / t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [paretoMeasure_eq_withDensity_ofReal, paretoPDFReal]
  have hfun : (fun x : ℝ ↦ paretoPDFReal t 1 x • truncate c x) =
      (Icc t c).indicator fun x ↦ t * x⁻¹ := by
    ext x
    have hpdf := paretoPDFReal_mul_rpow (r := 1) ht 1 x
    simp only [rpow_one, one_mul, sub_self, zero_sub, rpow_neg_one] at hpdf
    by_cases hx : t ≤ x
    · rw [indicator_of_mem (mem_Ici.2 hx)] at hpdf
      simp [truncate_apply, indicator_apply, abs_of_pos (ht.trans_le hx), hx, hpdf]
    · simp [paretoPDFReal, hx]
  rw [integral_paretoMeasure_eq ht.le zero_le_one, hfun, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ht (ht.trans_le hc)]

/-- The second raw moment of a Pareto law is finite exactly when the shape exceeds `2`. -/
theorem integrable_sq_paretoMeasure_iff (ht : 0 < t) (hr : 0 < r) :
    Integrable (fun x : ℝ => x ^ 2) (paretoMeasure t r) ↔ 2 < r := by
  simpa only [Nat.cast_ofNat] using integrable_pow_paretoMeasure_iff ht hr 2

/-- At or below shape `2`, the second raw moment of a nondegenerate Pareto law diverges. -/
theorem not_integrable_sq_paretoMeasure (ht : 0 < t) (hr : 0 < r) (h : r ≤ 2) :
    ¬ Integrable (fun x : ℝ => x ^ 2) (paretoMeasure t r) := by
  rw [integrable_sq_paretoMeasure_iff ht hr]
  exact not_lt.mpr h

/-- The variance of a Pareto law is `r * t² / ((r - 1)² * (r - 2))` when `2 < r`. -/
theorem variance_id_paretoMeasure (ht : 0 < t) (hr : 2 < r) :
    variance id (paretoMeasure t r) = r * t ^ 2 / ((r - 1) ^ 2 * (r - 2)) := by
  let _ : IsProbabilityMeasure (paretoMeasure t r) :=
    isProbabilityMeasure_paretoMeasure ht (by linarith)
  have hmem : MemLp id 2 (paretoMeasure t r) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    simpa only [id_eq] using (integrable_pow_paretoMeasure_iff ht (by linarith) 2).mpr hr
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_id_paretoMeasure ht (by linarith),
    integral_pow_paretoMeasure (n := 2) ht (by norm_num; linarith)]
  have hr1_ne : r - 1 ≠ 0 := by linarith
  have hr2_ne : r - 2 ≠ 0 := by linarith
  field_simp [hr1_ne, hr2_ne]
  ring

/-- The cdf of a nondegenerate Pareto law: it vanishes below the threshold and equals
`1 - (t / x) ^ r` on and above it. -/
@[simp]
theorem cdf_paretoMeasure_eq (ht : 0 < t) (hr : 0 < r) (x : ℝ) :
    cdf (paretoMeasure t r) x = if x < t then 0 else 1 - (t / x) ^ r := by
  rw [cdf_paretoMeasure_eq_integral ht hr]
  by_cases hx : x < t
  · rw [ite_eq_left hx]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [paretoPDFReal]
    simp [not_le.mpr (hy.trans_lt hx)]
  · rw [ite_eq_right hx]
    have htx : t ≤ x := not_lt.mp hx
    have hx0 : 0 < x := ht.trans_le htx
    have hrestrict : (∫ y in Set.Iic x, paretoPDFReal t r y) =
        ∫ y in Set.Ioc t x, paretoPDFReal t r y := by
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
        (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr le_rfl))
      filter_upwards [volume.ae_ne t] with y hyt hy
      rw [paretoPDFReal]
      have hnot : ¬ t ≤ y := fun hty =>
        hy.2 ⟨lt_of_le_of_ne hty (Ne.symm hyt), hy.1⟩
      simp [hnot]
    rw [hrestrict, ← intervalIntegral.integral_of_le htx]
    have heq : (∫ y in t..x, paretoPDFReal t r y) =
        ∫ y in t..x, (r * t ^ r) * y ^ (-(r + 1)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le htx] at hy
      simp [paretoPDFReal, hy.1]
    rw [heq]
    have hzero : (0 : ℝ) ∉ Set.uIcc t x := by
      rw [uIcc_of_le htx]
      exact fun h => (ht.trans_le h.1).ne' rfl
    rw [intervalIntegral.integral_const_mul, integral_rpow
      (Or.inr ⟨by linarith, hzero⟩)]
    have hexponent : -(r + 1) + 1 = -r := by ring
    rw [hexponent, Real.rpow_neg ht.le,
      Real.rpow_neg hx0.le, Real.div_rpow ht.le hx0.le]
    field_simp [hr.ne', (Real.rpow_pos_of_pos ht r).ne', (Real.rpow_pos_of_pos hx0 r).ne']
    ring

/-- The upper tail of a Pareto law above a level `x ≥ t` is `(t / x) ^ r`. At the threshold `t = 0`
the measure is zero, and so is the right-hand side. -/
theorem measureReal_paretoMeasure_Ioi (ht : 0 ≤ t) (hr : 0 < r) {x : ℝ} (hx : t ≤ x) :
    (paretoMeasure t r).real (Ioi x) = (t / x) ^ r := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [paretoMeasure_eq_withDensity_ofReal, paretoPDFReal, hr.ne']
  have := isProbabilityMeasure_paretoMeasure ht hr
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_paretoMeasure_eq ht hr,
    ite_eq_right hx.not_gt, sub_sub_cancel]

/-- The closed upper tail of a Pareto law from a level `x ≥ t` on is `(t / x) ^ r`. At the threshold
`t = 0` the measure is zero, and so is the right-hand side. -/
theorem measureReal_paretoMeasure_Ici (ht : 0 ≤ t) (hr : 0 < r) {x : ℝ} (hx : t ≤ x) :
    (paretoMeasure t r).real (Ici x) = (t / x) ^ r := by
  rw [← measureReal_congr Ioi_ae_eq_Ici, measureReal_paretoMeasure_Ioi ht hr hx]

/-- The integer part of a Pareto variable takes an integer value `k ≥ t` with probability
`(t / k) ^ r - (t / (k + 1)) ^ r`. At the threshold `t = 0` the measure is zero, and so is the
right-hand side. -/
theorem measureReal_paretoMeasure_floor_eq (ht : 0 ≤ t) (hr : 0 < r) {k : ℤ} (hk : t ≤ k) :
    (paretoMeasure t r).real {y | ⌊y⌋ = k} = (t / k) ^ r - (t / (k + 1)) ^ r := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [paretoMeasure_eq_withDensity_ofReal, paretoPDFReal, hr.ne']
  have := isProbabilityMeasure_paretoMeasure ht hr
  have hset : {y : ℝ | ⌊y⌋ = k} = Ici (k : ℝ) \ Ici ((k : ℝ) + 1) := by
    ext y
    simp [Int.floor_eq_iff]
  rw [hset, measureReal_sdiff (Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
    measureReal_paretoMeasure_Ici ht.le hr hk,
    measureReal_paretoMeasure_Ici ht.le hr (by linarith)]

/-- The upper tail of a Pareto law of threshold `t` and shape `r` is a power law of index `r` with
constant `t ^ r`. -/
theorem tendsto_rpow_mul_paretoMeasure_real_Ioi (ht : 0 ≤ t) (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ x ^ r * (paretoMeasure t r).real (Ioi x)) atTop (𝓝 (t ^ r)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t, eventually_gt_atTop 0] with x hx hx0
  rw [measureReal_paretoMeasure_Ioi ht hr hx, ← Real.mul_rpow hx0.le (by positivity),
    mul_div_cancel₀ _ hx0.ne']

/-- The tail of the absolute value under a Pareto law of nonnegative threshold is its upper
tail. -/
theorem measureReal_paretoMeasure_lt_abs (ht : 0 ≤ t) (hr : 0 < r) {x : ℝ} (hx : t ≤ x) :
    (paretoMeasure t r).real {y | x < |y|} = (t / x) ^ r := by
  rw [← measureReal_paretoMeasure_Ioi ht hr hx]
  refine measureReal_congr ?_
  filter_upwards [ae_paretoMeasure_mem_Ici t r] with y hy
  simp only [mem_Ioi, abs_of_nonneg (ht.trans hy)]

/-- Every nonpositive exponential rate is integrable under a nondegenerate Pareto law. -/
theorem integrable_exp_mul_id_paretoMeasure_of_nonpos (ht : 0 < t) (hr : 0 < r)
    {u : ℝ} (hu : u ≤ 0) :
    Integrable (fun x : ℝ => Real.exp (u * x)) (paretoMeasure t r) := by
  let _ : IsProbabilityMeasure (paretoMeasure t r) :=
    isProbabilityMeasure_paretoMeasure ht hr
  exact TauCeti.integrable_exp_mul_of_ge u t hu measurable_id.aemeasurable
    (ae_paretoMeasure_mem_Ici t r)

/-- The exponential of a multiple of the identity is integrable under a nondegenerate Pareto
law exactly when the rate is nonpositive. -/
@[simp]
theorem integrable_exp_mul_id_paretoMeasure_iff (ht : 0 < t) (hr : 0 < r) (u : ℝ) :
    Integrable (fun x : ℝ => Real.exp (u * x)) (paretoMeasure t r) ↔ u ≤ 0 := by
  let _ : IsProbabilityMeasure (paretoMeasure t r) :=
    isProbabilityMeasure_paretoMeasure ht hr
  have hmoment : ¬ Integrable (fun x : ℝ => x ^ r) (paretoMeasure t r) := fun h =>
    lt_irrefl r ((integrable_rpow_paretoMeasure_iff ht hr r).mp h)
  refine ⟨fun h => not_lt.mp fun hu => ?_, integrable_exp_mul_id_paretoMeasure_of_nonpos ht hr⟩
  exact TauCeti.not_integrable_exp_mul_of_not_integrable_rpow r
    (ae_paretoMeasure_mem_Ici t r) hr.le hmoment hu h

/-- The exact exponential-integrability domain of the identity under a nondegenerate Pareto law
is the nonpositive half-line. -/
@[simp]
theorem integrableExpSet_id_paretoMeasure (ht : 0 < t) (hr : 0 < r) :
    integrableExpSet id (paretoMeasure t r) = Set.Iic 0 := by
  ext u
  simpa [integrableExpSet, id_eq] using integrable_exp_mul_id_paretoMeasure_iff ht hr u

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {t r q : ℝ} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → ℝ}

/-- A real power of a Pareto random variable is integrable exactly below the shape parameter. -/
theorem integrable_rpow_paretoMeasure_iff (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hr : 0 < r) (q : ℝ) :
    Integrable (fun ω ↦ X ω ^ q) P ↔ q < r := by
  simpa only [Function.comp_def] using
    (integrable_comp_iff hX (f := fun x : ℝ ↦ x ^ q) (by fun_prop)).trans
      (TauCeti.Probability.integrable_rpow_paretoMeasure_iff ht hr q)

/-- The real-power moment of a Pareto random variable below the shape parameter. -/
theorem integral_rpow_paretoMeasure (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hr : 0 < r) (hq : q < r) :
    ∫ ω, X ω ^ q ∂P = r * t ^ q / (r - q) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ q), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_rpow_paretoMeasure ht hr hq]

/-- A natural power of a Pareto random variable is integrable exactly when its exponent is below
the shape parameter. -/
theorem integrable_pow_paretoMeasure_iff (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) P ↔ (n : ℝ) < r := by
  simpa only [Real.rpow_natCast] using
    hX.integrable_rpow_paretoMeasure_iff ht hr (n : ℝ)

/-- A Pareto random variable has a finite second raw moment exactly when the shape exceeds `2`. -/
theorem integrable_sq_paretoMeasure_iff (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hr : 0 < r) :
    Integrable (fun ω ↦ X ω ^ 2) P ↔ 2 < r := by
  simpa only [Nat.cast_ofNat] using hX.integrable_pow_paretoMeasure_iff ht hr 2

/-- The natural moments of a Pareto random variable below the shape parameter. -/
theorem integral_pow_paretoMeasure (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hn : (n : ℝ) < r) :
    ∫ ω, X ω ^ n ∂P = r * t ^ n / (r - n) := by
  have hr : 0 < r := (Nat.cast_nonneg n).trans_lt hn
  simpa only [Real.rpow_natCast] using hX.integral_rpow_paretoMeasure ht hr hn

/-- A Pareto random variable is integrable exactly when the shape exceeds one. -/
theorem integrable_paretoMeasure_iff (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hr : 0 < r) :
    Integrable X P ↔ 1 < r := by
  simpa only [pow_one, Nat.cast_one] using hX.integrable_pow_paretoMeasure_iff ht hr 1

/-- The expectation of a Pareto random variable above shape one. -/
theorem integral_paretoMeasure (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hr : 1 < r) :
    ∫ ω, X ω ∂P = r * t / (r - 1) := by
  have hr' : ((1 : ℕ) : ℝ) < r := by simpa only [Nat.cast_one] using hr
  simpa only [pow_one, Nat.cast_one] using
    hX.integral_pow_paretoMeasure (n := 1) ht hr'

/-- The truncated mean `E[X; |X| ≤ c]` of a Pareto random variable of threshold `t ≥ 0` and shape
`1` is `t log (c / t)` for `c ≥ t`. -/
theorem integral_truncate_paretoMeasure_one (hX : HasLaw X (paretoMeasure t 1) P) (ht : 0 ≤ t)
    {c : ℝ} (hc : t ≤ c) : ∫ ω, truncate c (X ω) ∂P = t * log (c / t) := by
  rw [← TauCeti.Probability.integral_truncate_paretoMeasure_one ht hc]
  exact hX.integral_comp (measurable_truncate c).aestronglyMeasurable

/-- The variance of a Pareto random variable above shape two. -/
theorem variance_paretoMeasure (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hr : 2 < r) :
    variance X P = r * t ^ 2 / ((r - 1) ^ 2 * (r - 2)) := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_paretoMeasure ht hr]

/-- A Pareto random variable has a finite exponential moment exactly at nonpositive rates. -/
theorem integrable_exp_mul_paretoMeasure_iff (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hr : 0 < r) (u : ℝ) :
    Integrable (fun ω ↦ Real.exp (u * X ω)) P ↔ u ≤ 0 := by
  simpa only [Function.comp_def] using
    (integrable_comp_iff hX (f := fun x : ℝ ↦ Real.exp (u * x)) (by fun_prop)).trans
      (TauCeti.Probability.integrable_exp_mul_id_paretoMeasure_iff ht hr u)

/-- The exponential-integrability domain of a Pareto random variable is the nonpositive
half-line. -/
theorem integrableExpSet_paretoMeasure (hX : HasLaw X (paretoMeasure t r) P)
    (ht : 0 < t) (hr : 0 < r) :
    integrableExpSet X P = Set.Iic 0 := by
  ext u
  simpa only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Iic] using
    hX.integrable_exp_mul_paretoMeasure_iff ht hr u

end ProbabilityTheory.HasLaw

end

end
