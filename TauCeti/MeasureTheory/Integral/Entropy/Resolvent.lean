/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Comparing means of `x log x` through resolvents

For `x, T ≥ 0` the function `x log x` has the integral representation

`x log x = ∫ t in 0..T, t / (x + t) - T + x log (x + T)`,

in which the last term is `x log T + O(x ^ 2 / T)` as `T → ∞`. Let `μ` and `ν` be finite measures
on `[0, ∞)` with finite second moments, equal masses and equal means. If the mean of `(x + t)⁻¹`
under `μ` is at most its mean under `ν` for every `t > 0`, it follows that the mean of `x log x`
under `μ` is at most its mean under `ν`. An inequality for the entropies of two positive functions
with the same mean therefore reduces to an inequality for the means of the reciprocals of their
translates.

## Main results

* `TauCeti.integral_div_add_eq_sub_mul_log_add_mul_log`: the integral representation of `x log x`.
* `TauCeti.integral_mul_log_le_integral_mul_log_of_forall_integral_inv_add_le`: the comparison
  of the means of `x log x`.
-/

public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace TauCeti

/-- The integral representation of `x log x` through the resolvents `(x + t)⁻¹`: for `x, T ≥ 0`,
the integral of `t / (x + t)` over `0 ≤ t ≤ T` is `T - x log (x + T) + x log x`. -/
theorem integral_div_add_eq_sub_mul_log_add_mul_log {x T : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) :
    ∫ t in 0..T, t / (x + t) = T - x * log (x + T) + x * log x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (1 : ℝ))]
    · simp
    · filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume] with t ht _
      rw [zero_add, div_self (by simpa using ht)]
  have hne (t : ℝ) (ht : t ∈ uIcc 0 T) : x + t ≠ 0 := by
    rw [uIcc_of_le hT] at ht
    linarith [ht.1]
  have hderiv (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun t ↦ t - x * log (x + t)) (t / (x + t)) t := by
    refine ((hasDerivAt_id' t).sub
      ((((hasDerivAt_id' t).const_add x).log (hne t ht)).const_mul x)).congr_deriv ?_
    field_simp [hne t ht]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (ContinuousOn.div (by fun_prop) (by fun_prop) hne).intervalIntegrable]
  simp

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The function `x log x` is integrable for a finite measure on `[0, ∞)` with finite second
moment. -/
private theorem integrable_mul_log (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hμ2 : MemLp id 2 μ) :
    Integrable (fun x ↦ x * log x) μ := by
  refine ((integrable_const 1).add hμ2.integrable_sq).mono'
    continuous_mul_log.aestronglyMeasurable ?_
  filter_upwards [hμ] with x hx
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h₁ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hx) hx.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_self hx.le) hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne'] at h₁
  simp only [Pi.add_apply, id_eq, norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- For large `T` the mean of `x log (x + T)` is close to `log T` times the mean of `x`. -/
private theorem integral_mul_log_add_bounds (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hμ2 : MemLp id 2 μ) {T : ℝ}
    (hT : 0 < T) :
    Integrable (fun x ↦ x * log (x + T)) μ ∧
      log T * ∫ x, x ∂μ ≤ ∫ x, x * log (x + T) ∂μ ∧
      ∫ x, x * log (x + T) ∂μ ≤ log T * ∫ x, x ∂μ + T⁻¹ * ∫ x, x ^ 2 ∂μ := by
  have hμ1 : Integrable (fun x : ℝ ↦ x) μ := hμ2.integrable one_le_two
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := hμ2.integrable_sq
  have hlow : ∀ᵐ x ∂μ, log T * x ≤ x * log (x + T) := by
    filter_upwards [hμ] with x hx
    rw [mul_comm]
    gcongr
    linarith
  have hupp : ∀ᵐ x ∂μ, x * log (x + T) ≤ log T * x + T⁻¹ * x ^ 2 := by
    filter_upwards [hμ] with x hx
    have h := log_le_sub_one_of_pos (show 0 < (x + T) / T by positivity)
    rw [log_div (by positivity) hT.ne', add_div, div_self hT.ne'] at h
    have := mul_le_mul_of_nonneg_left h hx
    calc x * log (x + T) ≤ x * log T + x * (x / T) := by linarith
      _ = _ := by ring
  have hint : Integrable (fun x ↦ x * log (x + T)) μ :=
    integrable_of_le_of_le (by fun_prop) hlow hupp (hμ1.const_mul _)
      ((hμ1.const_mul _).add (hsq.const_mul _))
  refine ⟨hint, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono_ae (hμ1.const_mul _) hint hlow
  · rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hμ1.const_mul _) (hsq.const_mul _)]
    exact integral_mono_ae hint ((hμ1.const_mul _).add (hsq.const_mul _)) hupp

/-- The integral representation of `x log x`, integrated against a finite measure. -/
private theorem integral_mul_log_eq (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hμ2 : MemLp id 2 μ) {T : ℝ}
    (hT : 0 < T) :
    IntervalIntegrable (fun t ↦ ∫ x, t / (x + t) ∂μ) volume 0 T ∧
      ∫ x, x * log x ∂μ =
        (∫ t in 0..T, ∫ x, t / (x + t) ∂μ) - T * μ.real univ + ∫ x, x * log (x + T) ∂μ := by
  have : IsFiniteMeasure (volume.restrict (uIoc 0 T)) := by
    rw [uIoc_of_le hT.le]
    infer_instance
  have hprod : Integrable (Function.uncurry fun t x : ℝ ↦ t / (x + t))
      ((volume.restrict (uIoc 0 T)).prod μ) := by
    refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc),
      Measure.quasiMeasurePreserving_snd.ae hμ] with p hp hx
    rw [uIoc_of_le hT.le] at hp
    have h0 : 0 < p.2 + p.1 := by linarith [hp.1]
    rw [Function.uncurry, norm_of_nonneg (div_nonneg hp.1.le h0.le), div_le_one h0]
    linarith
  refine ⟨intervalIntegrable_iff.2 hprod.integral_prod_left, ?_⟩
  have hlog := (integral_mul_log_add_bounds hμ hμ2 hT).1
  have hsub : Integrable (fun x ↦ T - x * log (x + T)) μ := (integrable_const T).sub hlog
  rw [intervalIntegral_integral_swap hprod, integral_congr_ae (hμ.mono fun x hx ↦
      integral_div_add_eq_sub_mul_log_add_mul_log hx hT.le),
    integral_add hsub (integrable_mul_log hμ hμ2),
    integral_sub (integrable_const T) hlog, integral_const, smul_eq_mul]
  ring

/-- **Comparison of the means of `x log x` through resolvents.** Let `μ` and `ν` be finite measures
on `[0, ∞)` with finite second moments, the same mass and the same mean. If the mean of
`(x + t)⁻¹` under `μ` is at most its mean under `ν` for every `t > 0`, then the mean of `x log x`
under `μ` is at most its mean under `ν`. -/
theorem integral_mul_log_le_integral_mul_log_of_forall_integral_inv_add_le
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hmass : μ.real univ = ν.real univ) (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (h : ∀ t, 0 < t → ∫ x, (x + t)⁻¹ ∂μ ≤ ∫ x, (x + t)⁻¹ ∂ν) :
    ∫ x, x * log x ∂μ ≤ ∫ x, x * log x ∂ν := by
  have hT (T : ℝ) (hT : 0 < T) :
      ∫ x, x * log x ∂μ ≤ ∫ x, x * log x ∂ν + T⁻¹ * ∫ x, x ^ 2 ∂μ := by
    obtain ⟨hμi, hμe⟩ := integral_mul_log_eq hμ hμ2 hT
    obtain ⟨hνi, hνe⟩ := integral_mul_log_eq hν hν2 hT
    have hle : ∫ t in 0..T, ∫ x, t / (x + t) ∂μ ≤ ∫ t in 0..T, ∫ x, t / (x + t) ∂ν := by
      refine intervalIntegral.integral_mono_on hT.le hμi hνi fun t ht ↦ ?_
      simp only [div_eq_mul_inv, integral_const_mul]
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp
      · exact mul_le_mul_of_nonneg_left (h t ht0) ht0.le
    have hμb := (integral_mul_log_add_bounds hμ hμ2 hT).2.2
    have hνb := (integral_mul_log_add_bounds hν hν2 hT).2.1
    rw [hμe, hνe, hmass]
    rw [hmean] at hμb
    linarith
  have hlim : Tendsto (fun T : ℝ ↦ ∫ x, x * log x ∂ν + T⁻¹ * ∫ x, x ^ 2 ∂μ) atTop
      (𝓝 (∫ x, x * log x ∂ν)) := by
    simpa using (tendsto_inv_atTop_zero.mul_const (∫ x, x ^ 2 ∂μ)).const_add (∫ x, x * log x ∂ν)
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hT)

end TauCeti
