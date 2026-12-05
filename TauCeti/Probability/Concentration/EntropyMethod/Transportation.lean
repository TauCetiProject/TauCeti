/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.Probability.Moments.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The transportation lemma

A centered random variable has a one-sided sub-Gaussian moment generating function with
variance proxy `v` exactly when changing the reference probability measure from `μ` to `ν`
increases its mean by at most `√(2 v D(ν ‖ μ))`. Only changes of measure with finite relative
entropy and an integrable observable are tested. This is the scalar bridge between exponential
moment bounds and transport-entropy inequalities.

The converse uses upper truncations and their exponential tilts. Their densities are bounded,
so the original observable remains integrable under each tilt. A uniform bound on the truncated
exponential moments then proves both integrability and the moment bound for the original
observable. The variance proxy may be zero.

## Main results

* `TauCeti.HasSubgammaMGF.integral_sub_le_sqrt_klDiv`: the change-of-measure bound.
* `TauCeti.hasSubgammaMGF_zero_iff_forall_klDiv`: the transportation lemma.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, Lemma 4.18 (p. 101).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {Z : Ω → ℝ} {v : ℝ≥0}

/-- A one-sided sub-Gaussian moment bound controls the increase of the mean under every
probability measure of finite relative entropy for which the observable is integrable. -/
theorem HasSubgammaMGF.integral_sub_le_sqrt_klDiv [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : HasSubgammaMGF (fun x ↦ Z x - ∫ y, Z y ∂μ) v 0 μ)
    (hZ : Integrable Z ν) (hν : klDiv ν μ ≠ ∞) :
    ∫ x, Z x ∂ν - ∫ x, Z x ∂μ ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal) := by
  set d := ∫ x, Z x ∂ν - ∫ x, Z x ∂μ
  set D := (klDiv ν μ).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have ht (t : ℝ) (ht : 0 ≤ t) : t * d ≤ D + v * t ^ 2 / 2 := by
    have hi := h.integrable_exp_mul ht (by simp)
    have hb := ofReal_integral_sub_log_integral_exp_le_klDiv
      ((hZ.sub (integrable_const _)).const_mul t) hi
    simp only [ENNReal.ofReal_le_iff_le_toReal hν, integral_const_mul, Pi.sub_apply] at hb
    rw [integral_sub hZ (integrable_const _)] at hb
    have hm := log_le_log (mgf_pos hi) (h.mgf_le ht (by simp))
    simp only [NNReal.coe_zero, zero_mul, sub_zero, mul_one, log_exp] at hm
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hb
    dsimp [mgf] at hm
    linarith
  by_cases hd : d ≤ 0
  · exact hd.trans (sqrt_nonneg _)
  have hq : ∀ t : ℝ, 0 ≤ (v : ℝ) / 2 * (t * t) + (-d) * t + D := by
    intro t
    by_cases ht0 : 0 ≤ t
    · nlinarith [ht t ht0]
    · have : 0 ≤ -d * t := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hs : 0 ≤ (v : ℝ) / 2 * (t * t) :=
        mul_nonneg (by positivity) (mul_self_nonneg t)
      linarith
  have hdisc := discrim_le_zero hq
  dsimp [discrim] at hdisc
  exact le_sqrt_of_sq_le (by nlinarith)

/-- The truncated log moment bound in the reverse direction of the transportation lemma. -/
private theorem log_mgf_min_le_of_forall_klDiv [IsProbabilityMeasure μ]
    (hZ : Integrable Z μ)
    (h : ∀ (ν : Measure Ω), IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → Integrable Z ν →
      ∫ x, Z x ∂ν - ∫ x, Z x ∂μ ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal))
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    log (mgf (fun x ↦ min (Z x) n) μ t) ≤ t * ∫ x, Z x ∂μ + v * t ^ 2 / 2 := by
  let W : Ω → ℝ := fun x ↦ min (Z x) n
  have hW : Integrable W μ := hZ.inf (integrable_const _)
  have he : Integrable (fun x ↦ exp (t * W x)) μ :=
    integrable_exp_mul_of_le t n ht hW.aemeasurable (ae_of_all _ fun x ↦ min_le_right _ _)
  have hb : ∀ᵐ x ∂μ, ‖exp (t * W x)‖ ≤ exp (t * n) := by
    filter_upwards [] with x
    rw [norm_of_nonneg (exp_nonneg _)]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
  let ν := μ.tilted (fun x ↦ t * W x)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted he
  have hZν : Integrable Z ν := (integrable_tilted_iff he Z).2 (by
    simpa only [smul_eq_mul] using hZ.bdd_mul he.aestronglyMeasurable hb)
  have hWν : Integrable W ν := (integrable_tilted_iff he W).2 (by
    simpa only [smul_eq_mul] using hW.bdd_mul he.aestronglyMeasurable hb)
  have hkl := klDiv_tilted_self he (hWν.const_mul t)
  have hfin : klDiv ν μ ≠ ∞ := by rw [hkl]; exact ENNReal.ofReal_ne_top
  have hD : (klDiv ν μ).toReal = t * ∫ x, W x ∂ν - log (mgf W μ t) := by
    have hid := toReal_klDiv_of_measure_eq
      (tilted_absolutelyContinuous μ (fun x ↦ t * W x)) (by simp)
    have heq : llr ν μ =ᵐ[ν] fun x ↦ t * W x - log (mgf W μ t) :=
      (tilted_absolutelyContinuous μ (fun x ↦ t * W x)).ae_le
      (log_rnDeriv_tilted_left_self he)
    rw [hid, integral_congr_ae heq, integral_sub (hWν.const_mul t) (integrable_const _),
      integral_const_mul]
    simp [mgf]
  have hmean : ∫ x, W x ∂ν ≤ ∫ x, Z x ∂μ + √(2 * (v : ℝ) * (klDiv ν μ).toReal) := by
    have := integral_mono hWν hZν (fun x ↦ min_le_left _ _)
    have := h ν inferInstance hfin hZν
    linarith
  have hs := sq_sqrt (by positivity : 0 ≤ 2 * (v : ℝ) * (klDiv ν μ).toReal)
  have hv := v.coe_nonneg
  have hD0 : 0 ≤ (klDiv ν μ).toReal := ENNReal.toReal_nonneg
  have hy : t * √(2 * (v : ℝ) * (klDiv ν μ).toReal) ≤
      (klDiv ν μ).toReal + v * t ^ 2 / 2 := by
    rcases hv.eq_or_lt with hv0 | hv0
    · simp [← hv0, hD0]
    · nlinarith [sq_nonneg ((v : ℝ) * t - √(2 * (v : ℝ) * (klDiv ν μ).toReal))]
  nlinarith [mul_le_mul_of_nonneg_left hmean ht]

/-- Removing the truncation in the reverse direction also establishes exponential integrability. -/
private theorem mgf_le_of_forall_klDiv [IsProbabilityMeasure μ] (hZ : Integrable Z μ)
    (h : ∀ (ν : Measure Ω), IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → Integrable Z ν →
      ∫ x, Z x ∂ν - ∫ x, Z x ∂μ ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal))
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x ↦ exp (t * Z x)) μ ∧
      mgf Z μ t ≤ exp (t * ∫ x, Z x ∂μ + v * t ^ 2 / 2) := by
  let F : ℕ → Ω → ℝ := fun n x ↦ exp (t * min (Z x) n)
  have hi (n : ℕ) : Integrable (F n) μ := integrable_exp_mul_of_le t n ht
    (hZ.aemeasurable.inf aemeasurable_const) (ae_of_all _ fun x ↦ min_le_right _ _)
  have hbound (n : ℕ) : ∫ x, F n x ∂μ ≤ exp (t * ∫ x, Z x ∂μ + v * t ^ 2 / 2) := by
    apply (log_le_log_iff (integral_exp_pos (hi n)) (exp_pos _)).1
    simpa only [log_exp, mgf] using log_mgf_min_le_of_forall_klDiv hZ h ht n
  have hlim (x : Ω) : Tendsto (fun n ↦ F n x) atTop (𝓝 (exp (t * Z x))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Z x))]
      with n hn using (congrArg (fun z ↦ exp (t * z)) (min_eq_left hn)).symm
  have hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ ENNReal.ofReal (F n x) := by
    filter_upwards [] with x n m hnm
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2
      (mul_le_mul_of_nonneg_left (min_le_min_left _ (Nat.cast_le.2 hnm)) ht))
  have hconv := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hi n).aemeasurable.ennreal_ofReal) hmono
    (ae_of_all _ fun x ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim x))
  have hb : ∫⁻ x, ENNReal.ofReal (exp (t * Z x)) ∂μ ≤
      ENNReal.ofReal (exp (t * ∫ x, Z x ∂μ + v * t ^ 2 / 2)) :=
    le_of_tendsto hconv (Eventually.of_forall fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun x ↦ exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbound n))
  have hiZ : Integrable (fun x ↦ exp (t * Z x)) μ :=
    ⟨(hZ.aemeasurable.const_mul t).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ exp_nonneg _)).2
        (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hiZ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hiZ (ae_of_all _ fun x ↦ exp_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hb

/-- **The transportation lemma.** An integrable observable has centered one-sided sub-Gaussian
exponential moments exactly when every probability measure of finite relative entropy under
which it is integrable increases its mean by at most `√(2 v D(ν ‖ μ))`.

Absolute continuity is implicit in finite relative entropy. -/
theorem hasSubgammaMGF_zero_iff_forall_klDiv [IsProbabilityMeasure μ] (hZ : Integrable Z μ) :
    HasSubgammaMGF (fun x ↦ Z x - ∫ y, Z y ∂μ) v 0 μ ↔
      ∀ (ν : Measure Ω), IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → Integrable Z ν →
        ∫ x, Z x ∂ν - ∫ x, Z x ∂μ ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal) := by
  refine ⟨fun h ν _ hν hZν ↦ h.integral_sub_le_sqrt_klDiv hZν hν, fun h ↦ ?_⟩
  have hm (t : ℝ) (ht : 0 ≤ t) := mgf_le_of_forall_klDiv hZ h ht
  refine ⟨fun t ht _ ↦ integrable_exp_mul_sub_const_iff.2 (hm t ht).1, fun t ht _ ↦ ?_⟩
  rw [mgf_sub_const]
  have hb := mul_le_mul_of_nonneg_right (hm t ht).2 (exp_nonneg (- (t * ∫ x, Z x ∂μ)))
  simp only [NNReal.coe_zero, zero_mul, sub_zero, mul_one]
  convert hb using 1
  · exact mul_comm _ _
  · rw [← exp_add]
    congr 1
    ring

end TauCeti
