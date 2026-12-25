/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.TruncatedMoment
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Slope
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Characteristic functions and truncated second moments

A law with mean `m` and finite second moment has a characteristic function `φ` with
`φ(t) = 1 + i m t - t² E[X²] / 2 + o(t²)`. When the second moment is infinite but the truncated
second moment `L₀ x = ∫_{[-x, x]} y² dμ` is slowly varying, the same expansion holds with
`L₀(1 / |t|)` in place of the second moment:

`φ(t) = 1 + i m t - t² L₀(1 / |t|) / 2 + o(t² L₀(1 / |t|))` as `t → 0`.

This is the input of the central limit theorem for summands of infinite variance.

## Proof

The integral of `exp (i t x) - 1 - i t x + (t x)² / 2` over `|x| ≤ 1 / |t|` is at most
`|t|³ / 6` times the third absolute moment truncated at `1 / |t|`, and the integral of
`exp (i t x) - 1 - i t x` over `|x| > 1 / |t|` is at most `2 |t|` times the first absolute moment
beyond `1 / |t|`. Under slow variation both are `o(t² L₀(1 / |t|))`.

If `x² μ {|y| > x} → c > 0`, then `L₀ x ∼ 2 c log x`, which gives the expansion with
`-c t² log (1 / |t|)`. For `c = 0` the function `L₀` need not vary slowly; the expansion follows by
subtracting the one of a Pareto law `π` with tail `x⁻²` from the one of `μ + π`.

## Main results

* `TauCeti.tendsto_charFun_sub_div_truncSecondMoment`: the expansion above, for a finite measure.
* `Filter.Tendsto.charFun_sub_div_log`: if `x² μ {|y| > x} → c`, with `c = 0` allowed, the remainder
  is `-c t² log (1 / |t|) + o(t² log (1 / |t|))`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Theorem 6.18, p. 139, and its proof.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti

variable {μ : Measure ℝ}

/-- A measure, finite on compact sets, with slowly varying truncated second moment has a finite
first moment. -/
private theorem integrable_id_of_isRegularlyVarying_truncSecondMoment
    [IsFiniteMeasureOnCompacts μ] (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) :
    Integrable (fun x ↦ x) μ := by
  refine (integrable_norm_iff (by fun_prop)).1 ?_
  simpa using integrable_abs_rpow_of_isRegularlyVarying_truncSecondMoment hL zero_le_one one_lt_two

/-- `1 / |t| → ∞` as `t → 0` with `t ≠ 0`. -/
private theorem tendsto_abs_inv_nhdsNE_zero : Tendsto (fun t : ℝ ↦ |t|⁻¹) (𝓝[≠] 0) atTop := by
  simpa only [norm_inv, Real.norm_eq_abs] using tendsto_norm_inv_nhdsNE_zero_atTop (α := ℝ)

/-- The second-order remainder at `t`, with the second moment truncated at `|t|⁻¹`: the cubic Taylor
bound applies on `|x| ≤ |t|⁻¹`, and `|exp (i t x) - 1 - i t x| ≤ 2 |t x|` beyond. -/
private theorem norm_charFun_sub_add_le [IsFiniteMeasure μ] (hμ : Integrable (fun x ↦ x) μ)
    (t : ℝ) :
    ‖charFun μ t - (μ.real univ + t * (∫ x, x ∂μ : ℝ) * I) +
        ((t ^ 2 * truncSecondMoment μ |t|⁻¹ / 2 : ℝ) : ℂ)‖ ≤
      |t| ^ 3 / 6 * ∫ x in Icc (-|t|⁻¹) |t|⁻¹, |x| ^ 3 ∂μ +
        2 * |t| * ∫ x in {x | |t|⁻¹ < |x|}, |x| ∂μ := by
  set r := |t|⁻¹
  have hS : MeasurableSet {x : ℝ | r < |x|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hc : {x : ℝ | r < |x|}ᶜ = Icc (-r) r := by ext; simp [abs_le]
  have hexp : Integrable (fun x : ℝ ↦ cexp (t * x * I)) μ := by
    refine .of_bound (by fun_prop) 1 (.of_forall fun x ↦ ?_)
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have hlin : Integrable (fun x : ℝ ↦ 1 + (t : ℂ) * x * I) μ :=
    (integrable_const _).add ((hμ.ofReal.const_mul _).mul_const _)
  have hsq : IntegrableOn (fun x : ℝ ↦ ((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ)) (Icc (-r) r) μ :=
    (by fun_prop : Continuous fun x : ℝ ↦ ((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ)).integrableOn_Icc
  have hmain : charFun μ t - (μ.real univ + t * (∫ x, x ∂μ : ℝ) * I) =
      ∫ x : ℝ, (cexp (t * x * I) - (1 + (t : ℂ) * x * I)) ∂μ := by
    rw [integral_sub hexp hlin, integral_add (integrable_const _)
      ((hμ.ofReal.const_mul _).mul_const _), charFun_apply_real, integral_mul_const,
      integral_const_mul, integral_complex_ofReal]
    simp
  have hL : ((t ^ 2 * truncSecondMoment μ r / 2 : ℝ) : ℂ) =
      ∫ x in Icc (-r) r, ((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) ∂μ := by
    rw [integral_complex_ofReal, integral_div, integral_const_mul, truncSecondMoment_def]
  have hsub : Integrable (fun x : ℝ ↦ cexp (t * x * I) - (1 + (t : ℂ) * x * I)) μ := hexp.sub hlin
  have hsplit : (∫ x : ℝ, (cexp (t * x * I) - (1 + (t : ℂ) * x * I)) ∂μ) +
      ∫ x in Icc (-r) r, ((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) ∂μ =
      (∫ x in Icc (-r) r, (cexp (t * x * I) - (1 + (t : ℂ) * x * I) +
        ((t ^ 2 * x ^ 2 / 2 : ℝ) : ℂ)) ∂μ) +
        ∫ x in {x | r < |x|}, (cexp (t * x * I) - (1 + (t : ℂ) * x * I)) ∂μ := by
    rw [integral_add hsub.integrableOn hsq, ← integral_add_compl hS hsub, hc]
    ring
  rw [hmain, hL, hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (by fun_prop : Continuous fun x : ℝ ↦ |t| ^ 3 / 6 * |x| ^ 3).integrableOn_Icc
      (.of_forall fun x ↦ ?_)
    have h := norm_exp_ofReal_mul_I_sub_le_cube (t * x)
    rw [abs_mul, mul_pow, mul_div_right_comm] at h
    convert h using 2
    push_cast
    ring
  · rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hμ.abs.const_mul _).integrableOn (.of_forall fun x ↦ ?_)
    simpa [mul_comm I, sub_sub, mul_assoc, abs_mul] using
      norm_inv_smul_exp_I_mul_ofReal_mul_ofReal_sub_one_sub_I_mul_ofReal_le (t * x) 1

/-- **The characteristic function near the origin.** Let `μ` be a finite measure on `ℝ` whose
truncated second moment `L₀` is slowly varying, with characteristic function `φ` and first moment
`m = ∫ x dμ`, which is then finite. As `t → 0` with `t ≠ 0`,
`(φ(t) - (μ(ℝ) + i m t)) / (t² L₀(1 / |t|)) → -1 / 2`. -/
theorem tendsto_charFun_sub_div_truncSecondMoment [IsFiniteMeasure μ]
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) :
    Tendsto (fun t : ℝ ↦ (charFun μ t - (μ.real univ + t * (∫ x, x ∂μ : ℝ) * I)) /
      ((t ^ 2 * truncSecondMoment μ |t|⁻¹ : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  have hμ := integrable_id_of_isRegularlyVarying_truncSecondMoment hL
  have hr := tendsto_abs_inv_nhdsNE_zero
  -- The first absolute moment beyond the level `x` is `o(L₀ x / x)`.
  have htail : Tendsto (fun x ↦ x * (∫ y in {y | x < |y|}, |y| ∂μ) / truncSecondMoment μ x) atTop
      (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_tail_div_truncSecondMoment hL one_lt_two)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦ abs_nonneg y) (by fun_prop)]
    simp [show (2 - 1 : ℝ) = 1 by norm_num, truncSecondMoment_nonneg, hx]
  have h3 := (tendsto_rpow_mul_setIntegral_Icc_div_truncSecondMoment hL
    (p := 3) (by norm_num)).comp hr
  have hbound := (h3.const_mul (1 / 6)).add ((htail.comp hr).const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at hbound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [hr.eventually hL.eventually_pos, self_mem_nhdsWithin] with t hLt ht0
  have ht : t ≠ 0 := ht0
  have htpos : 0 < |t| := abs_pos.2 ht
  have hden : 0 < t ^ 2 * truncSecondMoment μ |t|⁻¹ := by positivity
  have hrw (z : ℂ) : z / ((t ^ 2 * truncSecondMoment μ |t|⁻¹ : ℝ) : ℂ) - -1 / 2 =
      (z + ((t ^ 2 * truncSecondMoment μ |t|⁻¹ / 2 : ℝ) : ℂ)) /
        ((t ^ 2 * truncSecondMoment μ |t|⁻¹ : ℝ) : ℂ) := by
    have := ofReal_ne_zero.2 hden.ne'
    rw [ofReal_div, ofReal_ofNat, add_div, div_right_comm, div_self this]
    ring
  rw [hrw, norm_div, norm_real, Real.norm_of_nonneg hden.le]
  refine (div_le_div_of_nonneg_right (norm_charFun_sub_add_le hμ t) hden.le).trans_eq ?_
  simp only [Function.comp_apply, show (2 - 3 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one, inv_inv, Real.rpow_ofNat]
  rw [← sq_abs t]
  field_simp

/-- The case `c > 0` of `Filter.Tendsto.charFun_sub_div_log`, where `L₀ x ∼ 2 c log x` varies
slowly. -/
private theorem tendsto_charFun_sub_div_log_of_pos [IsFiniteMeasure μ] {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x ↦ x ^ 2 * μ.real {y | x < |y|}) atTop (𝓝 c)) :
    Integrable (fun x ↦ x) μ ∧
    Tendsto (fun t : ℝ ↦ (charFun μ t - (μ.real univ + t * (∫ x, x ∂μ : ℝ) * I)) /
      ((t ^ 2 * Real.log |t|⁻¹ : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (-c)) := by
  have hlog := h.truncSecondMoment_div_log
  have hL := isRegularlyVarying_log.of_tendsto_div hlog (by positivity)
  refine ⟨integrable_id_of_isRegularlyVarying_truncSecondMoment hL, ?_⟩
  have hr := tendsto_abs_inv_nhdsNE_zero
  have hlim := ((continuous_ofReal.tendsto _).comp (hlog.comp hr)).mul
    (tendsto_charFun_sub_div_truncSecondMoment hL)
  rw [show ((2 * c : ℝ) : ℂ) * (-1 / 2) = -c by push_cast; ring] at hlim
  refine hlim.congr' ((hr.eventually hL.eventually_pos).mono fun t ht ↦ ?_)
  have ht' := ofReal_ne_zero.2 ht.ne'
  simp only [Function.comp_apply, ofReal_div, ofReal_mul]
  rw [div_mul_div_comm, ← mul_div_mul_right _ ((t ^ 2 : ℝ) * (Real.log |t|⁻¹ : ℂ)) ht']
  congr 1 <;> ring

/-- **Tails of order `x⁻²` and the characteristic function.** Let `μ` be a finite measure on `ℝ`
with `x² μ {|y| > x} → c` as `x → ∞`, with characteristic function `φ` and first moment
`m = ∫ x dμ`, which is then finite. As `t → 0` with `t ≠ 0`,
`(φ(t) - (μ(ℝ) + i m t)) / (t² log (1 / |t|)) → -c`. The constant `c` may be `0`. -/
theorem _root_.Filter.Tendsto.charFun_sub_div_log [IsFiniteMeasure μ] {c : ℝ}
    (h : Tendsto (fun x ↦ x ^ 2 * μ.real {y | x < |y|}) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ (charFun μ t - (μ.real univ + t * (∫ x, x ∂μ : ℝ) * I)) /
      ((t ^ 2 * Real.log |t|⁻¹ : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (-c)) := by
  have hc : 0 ≤ c := ge_of_tendsto' h fun x ↦ by positivity
  -- Adding a Pareto law `π` with tail `x⁻²` makes the constant positive, and `φ` is additive.
  set π := paretoMeasure 1 2
  have : IsProbabilityMeasure π := isProbabilityMeasure_paretoMeasure one_pos two_pos
  have hπ : Tendsto (fun x ↦ x ^ 2 * π.real {y | x < |y|}) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun x hx ↦ ?_)
    dsimp only
    rw [Probability.measureReal_paretoMeasure_lt_abs zero_le_one two_pos hx, Real.rpow_two]
    field_simp
  have hν : Tendsto (fun x ↦ x ^ 2 * (μ + π).real {y | x < |y|}) atTop (𝓝 (c + 1)) := by
    refine (h.add hπ).congr fun x ↦ ?_
    rw [measureReal_add_apply, mul_add]
  obtain ⟨hiπ, hlimπ⟩ := tendsto_charFun_sub_div_log_of_pos one_pos hπ
  obtain ⟨hiν, hlimν⟩ := tendsto_charFun_sub_div_log_of_pos (by positivity) hν
  have hlim := hlimν.sub hlimπ
  rw [show -((c + 1 : ℝ) : ℂ) - -((1 : ℝ) : ℂ) = -c by push_cast; ring] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [← sub_div, charFun_add_measure, measureReal_add_apply,
    integral_add_measure (hiν.mono_measure (Measure.le_add_right le_rfl)) hiπ]
  push_cast
  ring_nf

end TauCeti
