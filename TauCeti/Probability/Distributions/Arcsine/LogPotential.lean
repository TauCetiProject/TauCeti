/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic
public import TauCeti.Probability.Distributions.Arcsine.Geometry
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The arcsine law is the logarithmic equilibrium measure of the unit interval

The arcsine law `arcsineMeasure` on `[0, 1]` has constant logarithmic potential there:
`∫ log |x - y| d arcsineMeasure (y) = -log 4` for every `x ∈ [0, 1]`. Writing `x = (1 + cos φ) / 2`
and `y = (1 + cos θ) / 2` with `θ` uniform on the circle, this is the classical integral
`∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`, which follows from the factorization
`|cos θ - cos φ| = |e^{iθ} - e^{iφ}| |e^{iθ} - e^{-iφ}| / 2` and Mathlib's circle average
`circleAverage (log ‖· - a‖) 0 1 = log⁺ ‖a‖`.

Consequently `∫∫ log |x - y| = -log 4` for the arcsine law, and by the conditional positive
definiteness of the logarithmic kernel (`integral_log_abs_sub_add_le`) every atomless probability
measure on `[0, 1]` with integrable logarithmic kernel has `∫∫ log |x - y| ≤ -log 4`, with
equality only for the arcsine law. In the language of potential theory, the arcsine law is the
equilibrium measure of `[0, 1]`, whose logarithmic capacity is `exp (-log 4) = 1 / 4`
(Anderson–Guionnet–Zeitouni, the capacity Check of §2.6; Ransford, *Potential Theory in the
Complex Plane*, Theorem 5.3.5).

## Main results

* `TauCeti.Probability.integral_log_abs_cos_sub_cos`: `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`.
* `TauCeti.Probability.integral_log_abs_sub_arcsineMeasure`: the potential of the arcsine law is
  `-log 4` on `[0, 1]`.
* `TauCeti.Probability.integrable_log_abs_sub_prod_arcsineMeasure`: the logarithmic kernel is
  integrable against `μ ⊗ arcsineMeasure` for every finite measure `μ` carried by `[0, 1]`.
* `TauCeti.Probability.integral_log_abs_sub_prod_arcsineMeasure`: the logarithmic energy
  identity `∫∫ log |x - y| = -log 4`.
* `TauCeti.Probability.integral_log_abs_sub_prod_le_neg_log_four` and
  `TauCeti.Probability.integral_log_abs_sub_prod_eq_neg_log_four_iff`: the extremal property and
  its uniqueness.

## References

* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995, §5.3.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, §2.6.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter

namespace TauCeti.Probability

/-- The angles with a given cosine form a Lebesgue-null set. -/
private theorem ae_cos_ne (φ : ℝ) : ∀ᵐ θ : ℝ, cos θ ≠ cos φ := by
  have hsub : {θ : ℝ | cos θ = cos φ} ⊆
      (range fun k : ℤ ↦ 2 * k * π + φ) ∪ range fun k : ℤ ↦ 2 * k * π - φ := by
    intro θ hθ
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 (Eq.symm hθ)
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩
  have hnull : volume {θ : ℝ | cos θ = cos φ} = 0 :=
    ((countable_range _).union (countable_range _)).mono hsub |>.measure_zero volume
  rw [ae_iff]
  simpa using hnull

/-- Off the angles with the same cosine, `log |cos φ - cos θ|` is the sum of the logarithmic
distances from `e^{iθ}` to `e^{iφ}` and to `e^{-iφ}`, minus `log 2`. -/
private theorem log_abs_cos_sub_cos_eq {φ θ : ℝ} (h : cos θ ≠ cos φ) :
    Real.log |cos φ - cos θ| =
      Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖ +
        Real.log ‖circleMap 0 1 θ - (starRingEnd ℂ) (circleMap 0 1 φ)‖ - Real.log 2 := by
  set p := ‖circleMap 0 1 θ - circleMap 0 1 φ‖
  set q := ‖circleMap 0 1 θ - (starRingEnd ℂ) (circleMap 0 1 φ)‖
  have hp : p ^ 2 = (cos θ - cos φ) ^ 2 + (sin θ - sin φ) ^ 2 := by
    simp only [p, Complex.sq_norm, Complex.normSq_apply, circleMap_zero, Complex.ofReal_one,
      one_mul, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hq : q ^ 2 = (cos θ - cos φ) ^ 2 + (sin θ + sin φ) ^ 2 := by
    simp only [q, Complex.sq_norm, Complex.normSq_apply, circleMap_zero, Complex.ofReal_one,
      one_mul, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hpq : p * q = 2 * |cos φ - cos θ| := by
    have hsq : (p * q) ^ 2 = (2 * |cos φ - cos θ|) ^ 2 := by
      have e1 : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
      have e2 : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
      rw [mul_pow, hp, hq, mul_pow, sq_abs]
      linear_combination (sin θ ^ 2 + (1 - cos θ ^ 2) + 2 * (cos θ - cos φ) ^ 2 - 2 * sin φ ^ 2) *
          e1 + (sin φ ^ 2 + (1 - cos φ ^ 2) + 2 * (cos θ - cos φ) ^ 2 - 2 * (1 - cos θ ^ 2)) * e2
    exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
  have hc : |cos φ - cos θ| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 h.symm)
  have hpq0 : p * q ≠ 0 := by rw [hpq]; positivity
  rw [← Real.log_mul (left_ne_zero_of_mul hpq0) (right_ne_zero_of_mul hpq0), hpq,
    Real.log_mul two_ne_zero hc]
  ring

/-- `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`: the logarithmic potential of the uniform angle
law, read through the cosine. -/
theorem integral_log_abs_cos_sub_cos (φ : ℝ) :
    ∫ θ in 0..2 * π, Real.log |cos φ - cos θ| = -(2 * π) * Real.log 2 := by
  set a : ℂ := circleMap 0 1 φ
  have ha : ‖a‖ = 1 := by simp [a]
  have hb : ‖(starRingEnd ℂ) a‖ = 1 := by rw [Complex.norm_conj, ha]
  have hia : CircleIntegrable (fun z ↦ Real.log ‖z - a‖) 0 1 :=
    (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
  have hib : CircleIntegrable (fun z ↦ Real.log ‖z - (starRingEnd ℂ) a‖) 0 1 :=
    (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
  have hcongr : ∫ θ in 0..2 * π, Real.log |cos φ - cos θ| =
      ∫ θ in 0..2 * π, ((Real.log ‖circleMap 0 1 θ - a‖ +
        Real.log ‖circleMap 0 1 θ - (starRingEnd ℂ) a‖) - Real.log 2) :=
    intervalIntegral.integral_congr_ae ((ae_cos_ne φ).mono fun θ hθ _ ↦
      log_abs_cos_sub_cos_eq hθ)
  have hsum : circleAverage ((fun z ↦ Real.log ‖z - a‖) +
      fun z ↦ Real.log ‖z - (starRingEnd ℂ) a‖) 0 1 = 0 := by
    rw [circleAverage_add hia hib, circleAverage_log_norm_sub_const_eq_posLog,
      circleAverage_log_norm_sub_const_eq_posLog, ha, hb, Real.posLog_one, add_zero]
  have hI : IntervalIntegrable (fun θ ↦ Real.log ‖circleMap 0 1 θ - a‖ +
      Real.log ‖circleMap 0 1 θ - (starRingEnd ℂ) a‖) volume 0 (2 * π) := hia.add hib
  have hint : ∫ θ in 0..2 * π, (Real.log ‖circleMap 0 1 θ - a‖ +
      Real.log ‖circleMap 0 1 θ - (starRingEnd ℂ) a‖) = 0 := by
    rw [circleAverage_def, smul_eq_mul, mul_eq_zero] at hsum
    simpa only [Pi.add_apply] using hsum.resolve_left (inv_ne_zero (by positivity))
  rw [hcongr, intervalIntegral.integral_sub hI intervalIntegrable_const,
    intervalIntegral.integral_const, hint, smul_eq_mul]
  ring

/-- Integrals against the arcsine law are averages over a uniform angle of the rescaled
cosine. -/
private theorem integral_arcsineMeasure_eq_intervalIntegral (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ y, g y ∂arcsineMeasure = (2 * π)⁻¹ * ∫ θ in 0..2 * π, g ((cos θ + 1) / 2) := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hc : Continuous (cos_periodic.lift : AddCircle (2 * π) → ℝ) := Real.Angle.continuous_cos
  rw [← map_add_one_div_two_cos_haarAddCircle,
    integral_map (by fun_prop) hg.aestronglyMeasurable, AddCircle.integral_haarAddCircle,
    smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  simp only [Function.Periodic.lift_coe]

/-- **The logarithmic potential of the arcsine law.** For `x ∈ [0, 1]`,
`∫ log |x - y| d arcsineMeasure (y) = -log 4`. -/
theorem integral_log_abs_sub_arcsineMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y, Real.log |x - y| ∂arcsineMeasure = -Real.log 4 := by
  set φ := arccos (2 * x - 1)
  have hφ : cos φ = 2 * x - 1 := Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])
  have hmeas : Measurable fun y : ℝ ↦ Real.log |x - y| := by fun_prop
  have hint : IntervalIntegrable (fun θ ↦ Real.log |cos φ - cos θ|) volume 0 (2 * π) := by
    by_contra h
    have := integral_log_abs_cos_sub_cos φ
    rw [intervalIntegral.integral_undef h] at this
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith [pi_pos]
  rw [integral_arcsineMeasure_eq_intervalIntegral _ hmeas]
  have hcongr : ∫ θ in 0..2 * π, Real.log |x - (cos θ + 1) / 2| =
      ∫ θ in 0..2 * π, (Real.log |cos φ - cos θ| - Real.log 2) := by
    refine intervalIntegral.integral_congr_ae ((ae_cos_ne φ).mono fun θ hθ _ ↦ ?_)
    have hne : cos φ - cos θ ≠ 0 := sub_ne_zero.2 hθ.symm
    rw [show x - (cos θ + 1) / 2 = (cos φ - cos θ) / 2 by rw [hφ]; ring, abs_div,
      abs_two, Real.log_div (abs_ne_zero.2 hne) two_ne_zero]
  rw [hcongr, intervalIntegral.integral_sub hint intervalIntegrable_const,
    integral_log_abs_cos_sub_cos, intervalIntegral.integral_const, smul_eq_mul,
    show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
  field_simp
  ring

/-- The logarithmic kernel at a point of `[0, 1]` is integrable against the arcsine law. -/
theorem integrable_log_abs_sub_arcsineMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun y ↦ Real.log |x - y|) arcsineMeasure := by
  by_contra h
  have := integral_log_abs_sub_arcsineMeasure hx
  rw [integral_undef h] at this
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  linarith

/-- For `x ∈ [0, 1]` the absolute logarithmic kernel has integral `log 4` against the arcsine
law, since `log |x - y| ≤ 0` on the unit square. -/
private theorem integral_norm_log_abs_sub_arcsineMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y, ‖Real.log |x - y|‖ ∂arcsineMeasure = Real.log 4 := by
  have hae : (fun y ↦ ‖Real.log |x - y|‖) =ᵐ[arcsineMeasure] fun y ↦ -Real.log |x - y| := by
    filter_upwards [ae_mem_Ioo_arcsineMeasure] with y hy
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (abs_nonneg _) ?_)]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rw [integral_congr_ae hae, integral_neg, integral_log_abs_sub_arcsineMeasure hx, neg_neg]

/-- The logarithmic kernel is integrable against `μ ⊗ arcsineMeasure` for every finite measure
`μ` carried by `[0, 1]`. -/
theorem integrable_log_abs_sub_prod_arcsineMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod arcsineMeasure) := by
  have hmeas : Measurable fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2| := by fun_prop
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨hμ.mono fun x hx ↦ integrable_log_abs_sub_arcsineMeasure hx, ?_⟩
  refine (integrable_const (Real.log 4)).congr ?_
  filter_upwards [hμ] with x hx
  exact (integral_norm_log_abs_sub_arcsineMeasure hx).symm

/-- Against a probability measure carried by `[0, 1]`, the arcsine potential integrates to
`-log 4`. -/
private theorem integral_log_abs_sub_prod_arcsineMeasure_of_ae {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) :
    ∫ z, Real.log |z.1 - z.2| ∂μ.prod arcsineMeasure = -Real.log 4 := by
  rw [integral_prod _ (integrable_log_abs_sub_prod_arcsineMeasure hμ)]
  rw [integral_congr_ae (hμ.mono fun x hx ↦ integral_log_abs_sub_arcsineMeasure hx)]
  simp

/-- The arcsine law is carried by `[0, 1]`. -/
private theorem ae_mem_Icc_arcsineMeasure : ∀ᵐ x ∂arcsineMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_mem_Ioo_arcsineMeasure.mono fun _ hx ↦ Ioo_subset_Icc_self hx

/-- **The logarithmic energy of the arcsine law.** `∫∫ log |x - y| = -log 4`. -/
theorem integral_log_abs_sub_prod_arcsineMeasure :
    ∫ z, Real.log |z.1 - z.2| ∂arcsineMeasure.prod arcsineMeasure = -Real.log 4 :=
  integral_log_abs_sub_prod_arcsineMeasure_of_ae ae_mem_Icc_arcsineMeasure

/-- **The arcsine law maximizes `∫∫ log |x - y|` on `[0, 1]`.** Every atomless probability measure
carried by `[0, 1]` whose logarithmic kernel is integrable has `∫∫ log |x - y| ≤ -log 4`. -/
theorem integral_log_abs_sub_prod_le_neg_log_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hint : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) :
    ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ ≤ -Real.log 4 := by
  have h := integral_log_abs_sub_add_le (by simp) hint
    (integrable_log_abs_sub_prod_arcsineMeasure ae_mem_Icc_arcsineMeasure)
    (integrable_log_abs_sub_prod_arcsineMeasure hμ)
  rw [integral_log_abs_sub_prod_arcsineMeasure,
    integral_log_abs_sub_prod_arcsineMeasure_of_ae hμ] at h
  linarith

/-- **Uniqueness of the equilibrium measure of `[0, 1]`.** Among atomless probability measures
carried by `[0, 1]` with integrable logarithmic kernel, the arcsine law is the only one with
`∫∫ log |x - y| = -log 4`. -/
theorem integral_log_abs_sub_prod_eq_neg_log_four_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hint : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) :
    ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ = -Real.log 4 ↔ μ = arcsineMeasure := by
  rw [← integral_log_abs_sub_add_eq_iff (by simp) hint
    (integrable_log_abs_sub_prod_arcsineMeasure ae_mem_Icc_arcsineMeasure)
    (integrable_log_abs_sub_prod_arcsineMeasure hμ), integral_log_abs_sub_prod_arcsineMeasure,
    integral_log_abs_sub_prod_arcsineMeasure_of_ae hμ]
  constructor <;> intro h <;> linarith

end TauCeti.Probability
