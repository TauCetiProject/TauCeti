/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.InfinitelyDivisible.LaplaceExponent
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.FrullaniExp
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.HalfLine
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# The Lévy–Khintchine triplet of a gamma law

The gamma law of shape `a > 0` and rate `r > 0` has the triplet
`(a (1 - e^{-r}) / r, 0, a x⁻¹ e^{-r x} dx on (0, ∞))`. The Lévy measure is infinite but integrates
`x`, and the drift is `∫_{(0, 1]} x dν`: what remains of it once the small jumps are no longer
compensated is `0`. The subordinator Laplace exponent of the triplet is therefore

`Φ(s) = a ∫_0^∞ (1 - e^{-s x}) x⁻¹ e^{-r x} dx = a log (1 + s / r)`,

by Frullani's integral. So the law with this triplet, which is carried by `[0, ∞)`, has the Laplace
transform `(1 + s / r) ^ (-a)` of the gamma law, and a law on `[0, ∞)` is determined by its Laplace
transform.

## Main definitions

* `TauCeti.gammaLevyMeasure a r`: the measure `a x⁻¹ e^{-r x} dx` on `(0, ∞)`.
* `TauCeti.LevyTriplet.gamma a hr`: the triplet
  `(a (1 - e^{-r}) / r, 0, a x⁻¹ e^{-r x} dx on (0, ∞))`, for `a ≥ 0` and `r > 0`.

## Main results

* `TauCeti.integral_gammaLevyMeasure`: integrals against the gamma Lévy measure.
* `TauCeti.integrable_id_gammaLevyMeasure`: it integrates `x` for `r > 0`.
* `TauCeti.LevyTriplet.gamma_drift_sub_setIntegral_eq_zero`: the drift is `∫_{(0, 1]} x dν`.
* `TauCeti.LevyTriplet.smul_gamma`: scaling the triplet by `c` multiplies the shape by `c`.
* `TauCeti.laplaceExponent_gamma`: its Laplace exponent is `a log (1 + s / r)` for `s > -r`.
* `TauCeti.hasLevyTriplet_gammaMeasure`: the gamma law of shape `a > 0` and rate `r > 0` has the
  triplet `LevyTriplet.gamma a hr`.
* `TauCeti.hasLevyTriplet_gamma_iff`: for `a > 0`, a law has this triplet iff it is the gamma law
  of shape `a` and rate `r`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Example 8.10.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti

/-- The Lévy measure `a x⁻¹ e^{-r x} dx` on `(0, ∞)` of the gamma law of shape `a` and rate `r`. -/
def gammaLevyMeasure (a : ℝ≥0) (r : ℝ) : Measure ℝ :=
  a • (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (x⁻¹ * Real.exp (-(r * x)))

/-- Unfolding `gammaLevyMeasure`. -/
theorem gammaLevyMeasure_def (a : ℝ≥0) (r : ℝ) :
    gammaLevyMeasure a r = a • (volume.restrict (Ioi 0)).withDensity
      fun x ↦ ENNReal.ofReal (x⁻¹ * Real.exp (-(r * x))) :=
  (rfl)

/-- The gamma Lévy measure of shape `0` is `0`. -/
@[simp]
theorem gammaLevyMeasure_zero_left (r : ℝ) : gammaLevyMeasure 0 r = 0 := by
  simp [gammaLevyMeasure_def]

/-- Scaling the gamma Lévy measure by `c` multiplies the shape by `c`. -/
@[simp]
theorem smul_gammaLevyMeasure (c a : ℝ≥0) (r : ℝ) :
    c • gammaLevyMeasure a r = gammaLevyMeasure (c * a) r := by
  simp only [gammaLevyMeasure_def, smul_smul]

/-- The gamma Lévy measure has no atoms. -/
instance (a : ℝ≥0) (r : ℝ) : NullSingletonClass (gammaLevyMeasure a r) :=
  ⟨fun x ↦ by simp [gammaLevyMeasure_def]⟩

/-- The gamma Lévy measure is carried by `(0, ∞)`. -/
theorem ae_pos_gammaLevyMeasure (a : ℝ≥0) (r : ℝ) : ∀ᵐ x ∂gammaLevyMeasure a r, 0 < x := by
  rw [gammaLevyMeasure_def]
  exact Measure.ae_smul_measure
    ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)) a

/-- The density `x⁻¹ e^{-r x}` is nonnegative on `(0, ∞)`. -/
private theorem ae_nonneg_gammaDensity (r : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x⁻¹ * Real.exp (-(r * x)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  positivity

/-- The integral of `f` against the gamma Lévy measure is `a ∫_0^∞ x⁻¹ e^{-r x} f x dx`. -/
theorem integral_gammaLevyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ≥0) (r : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂gammaLevyMeasure a r =
      (a : ℝ) • ∫ x in Ioi 0, (x⁻¹ * Real.exp (-(r * x))) • f x := by
  rw [gammaLevyMeasure_def, integral_smul_nnreal_measure,
    MeasureTheory.integral_withDensity_ofReal (by fun_prop) (ae_nonneg_gammaDensity r),
    NNReal.smul_def]

/-- For `r > 0`, the gamma Lévy measure integrates `x`. -/
theorem integrable_id_gammaLevyMeasure (a : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ x) (gammaLevyMeasure a r) := by
  rw [gammaLevyMeasure_def]
  refine ((MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop)
    (ae_nonneg_gammaDensity r)).2 ?_).smul_measure_nnreal
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hr) 0).congr_fun
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul]
  field_simp

/-- For `r > 0`, the gamma Lévy measure integrates `min 1 x`. -/
theorem integrable_min_one_gammaLevyMeasure (a : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ min 1 x) (gammaLevyMeasure a r) :=
  (integrable_id_gammaLevyMeasure a hr).mono' (by fun_prop) <|
    (ae_pos_gammaLevyMeasure a r).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one hx.le)]
      exact min_le_right _ _

/-- For `r ≠ 0`, the small jumps of the gamma Lévy measure have the integral
`∫_{(0, 1]} x dν = a (1 - e^{-r}) / r`. -/
theorem setIntegral_Ioc_gammaLevyMeasure (a : ℝ≥0) {r : ℝ} (hr : r ≠ 0) :
    ∫ x in Ioc 0 1, x ∂gammaLevyMeasure a r = a * ((1 - Real.exp (-r)) / r) := by
  have hexp : ∫ x in Ioc (0 : ℝ) 1, Real.exp (-(r * x)) = (1 - Real.exp (-r)) / r := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [← neg_mul]
    rw [integral_exp_mul (neg_ne_zero.2 hr), mul_one, mul_zero, Real.exp_zero, div_neg,
      ← neg_div, neg_sub]
  -- On `(0, ∞)` the density times the jump size is `e^{-r x}`.
  have hcongr : ∫ x in Ioi 0, (x⁻¹ * Real.exp (-(r * x))) • (Ioc 0 1).indicator (fun x ↦ x) x =
      ∫ x in Ioi 0, (Ioc 0 1).indicator (fun x ↦ Real.exp (-(r * x))) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    by_cases h : x ∈ Ioc 0 1
    · simp only [indicator_of_mem h, smul_eq_mul]
      field_simp
    · simp only [indicator_of_notMem h, smul_zero]
  rw [← integral_indicator measurableSet_Ioc, integral_gammaLevyMeasure, hcongr,
    setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    hexp, smul_eq_mul]

namespace LevyTriplet

/-- The triplet `(a (1 - e^{-r}) / r, 0, a x⁻¹ e^{-r x} dx on (0, ∞))`. For `a > 0` it is the
triplet of the gamma law of shape `a` and rate `r`; for `a = 0` it is `(0, 0, 0)`. -/
def gamma (a : ℝ≥0) {r : ℝ} (hr : 0 < r) : LevyTriplet where
  drift := a * ((1 - Real.exp (-r)) / r)
  gaussVar := 0
  levyMeasure := gammaLevyMeasure a r
  measure_zero := measure_singleton 0
  lintegral_min_lt_top :=
    lintegral_min_one_sq_lt_top_of_integrable_min_one (integrable_min_one_gammaLevyMeasure a hr)

variable (a : ℝ≥0) {r : ℝ} (hr : 0 < r)

/-- The drift of the gamma triplet is `a (1 - e^{-r}) / r`. -/
@[simp]
theorem gamma_drift : (gamma a hr).drift = a * ((1 - Real.exp (-r)) / r) :=
  (rfl)

/-- The gamma triplet has no Gaussian part. -/
@[simp]
theorem gamma_gaussVar : (gamma a hr).gaussVar = 0 :=
  (rfl)

/-- The Lévy measure of the gamma triplet is `a x⁻¹ e^{-r x} dx` on `(0, ∞)`. -/
@[simp]
theorem gamma_levyMeasure : (gamma a hr).levyMeasure = gammaLevyMeasure a r :=
  (rfl)

/-- Scaling the gamma triplet by `c` multiplies the shape by `c`. -/
@[simp]
theorem smul_gamma (c : ℝ≥0) : c • gamma a hr = gamma (c * a) hr := by
  ext <;> simp [mul_assoc]

/-- The drift of the gamma triplet is the integral `∫_{(0, 1]} x dν` of its small jumps: no drift
remains once they are no longer compensated. -/
theorem gamma_drift_sub_setIntegral_eq_zero :
    (gamma a hr).drift - ∫ x in Ioc 0 1, x ∂(gamma a hr).levyMeasure = 0 := by
  rw [gamma_drift, gamma_levyMeasure, setIntegral_Ioc_gammaLevyMeasure a hr.ne', sub_self]

end LevyTriplet

/-- **The Laplace exponent of the gamma triplet** is `a log (1 + s / r)` for `s > -r`, by
Frullani's integral. -/
@[simp]
theorem laplaceExponent_gamma (a : ℝ≥0) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : -r < s) :
    laplaceExponent (.gamma a hr) s = a * Real.log (1 + s / r) := by
  have hint : ∫ x in Ioi 0, (x⁻¹ * Real.exp (-(r * x))) • (1 - Real.exp (-(s * x))) =
      Real.log ((r + s) / r) := by
    rw [← Real.integral_Ioi_inv_mul_exp_neg_mul_sub hr (by linarith)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [add_mul, neg_add, Real.exp_add, smul_eq_mul]
    ring
  rw [laplaceExponent_apply, LevyTriplet.gamma_drift_sub_setIntegral_eq_zero,
    LevyTriplet.gamma_levyMeasure, integral_gammaLevyMeasure, hint, zero_mul, zero_add, add_div,
    div_self hr.ne', smul_eq_mul]

/-- **The triplet of a gamma law.** The gamma law of shape `a > 0` and rate `r > 0` has the triplet
`(a (1 - e^{-r}) / r, 0, a x⁻¹ e^{-r x} dx on (0, ∞))`. -/
theorem hasLevyTriplet_gammaMeasure {a : ℝ≥0} (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    HasLevyTriplet (gammaMeasure a r) (.gamma a hr) := by
  obtain ⟨μ, -, hμ⟩ := (LevyTriplet.gamma a hr).exists_hasLevyTriplet
  have := hμ.isProbabilityMeasure
  have := isProbabilityMeasure_gammaMeasure (NNReal.coe_pos.2 ha) hr
  -- The law `μ` with this triplet is carried by `[0, ∞)`.
  have hIio : μ (Iio 0) = 0 := hμ.measure_Iio_zero_eq_zero (LevyTriplet.gamma_gaussVar a hr)
    ((ae_pos_gammaLevyMeasure a r).mono fun _ ↦ le_of_lt) (integrable_min_one_gammaLevyMeasure a hr)
    (LevyTriplet.gamma_drift_sub_setIntegral_eq_zero a hr).ge
  -- It has the Laplace transform of the gamma law, which determines it.
  suffices μ = gammaMeasure a r from this ▸ hμ
  refine Measure.ext_of_mgf_eqOn_Iio
    ((measure_eq_zero_iff_ae_notMem.1 hIio).mono fun _ ↦ notMem_Iio.1)
    ((Probability.ae_pos_gammaMeasure a r).mono fun _ ↦ le_of_lt) fun t (ht : t < 0) ↦ ?_
  have hbase : 0 < 1 - t / r := by
    have := div_neg_of_neg_of_pos ht hr
    linarith
  calc mgf id μ t = ∫ x, Real.exp (-(-t * x)) ∂μ := by simp [mgf]
    _ = Real.exp (-(a * Real.log (1 - t / r))) := by
      rw [hμ.integral_exp_neg hIio (by linarith), laplaceExponent_gamma a hr (by linarith),
        neg_div, ← sub_eq_add_neg]
    _ = mgf id (gammaMeasure a r) t := by
      rw [Probability.mgf_id_gammaMeasure (NNReal.coe_pos.2 ha) hr (ht.trans hr),
        Real.rpow_def_of_pos hbase, mul_neg, mul_comm]

/-- For `a > 0`, a measure on `ℝ` has the triplet `(a (1 - e^{-r}) / r, 0, a x⁻¹ e^{-r x} dx on
(0, ∞))` iff it is the gamma law of shape `a` and rate `r`. -/
@[simp]
theorem hasLevyTriplet_gamma_iff {μ : Measure ℝ} {a : ℝ≥0} (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    HasLevyTriplet μ (.gamma a hr) ↔ μ = gammaMeasure a r :=
  ⟨fun h ↦ h.measure_eq (hasLevyTriplet_gammaMeasure ha hr),
    fun h ↦ h ▸ hasLevyTriplet_gammaMeasure ha hr⟩

end TauCeti
