/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Interval
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Entropy.Basic

/-!
# Comparing means of `x log x` through resolvents

For `x ≥ 0` and `T > 0`, `TauCeti.integral_div_add_eq_sub_mul_log_add_mul_log` gives

`x log x = (∫ t in 0..T, t / (x + t)) - T + x log T + x log (1 + x / T)`.

For `T ≥ 1` the last term lies between zero and `x log x + 1`. Its integral therefore tends to
zero for any finite measure on `[0, ∞)` for which `x log x` is integrable. For two such measures
with equal masses and equal means, comparing the means of `(x + t)⁻¹` for all `t > 0` suffices
to compare the means of `x log x`. A finite moment of some order `p > 1` suffices for
integrability by `MeasureTheory.MemLp.integrable_mul_log`.

## Main results

* `TauCeti.integral_mul_log_le_integral_mul_log_of_forall_integral_inv_add_le`: the comparison
  of the means of `x log x`.
-/

public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace TauCeti

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The remainder in the truncated integral representation tends to zero in mean. -/
private theorem tendsto_integral_mul_log_div_add_one (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (hlog : Integrable (fun x ↦ x * log x) μ) :
    Tendsto (fun T : ℝ ↦ ∫ x, x * log (x / T + 1) ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ x * log x + 1)
    (.of_forall fun T ↦ by fun_prop) ?_ (hlog.add (integrable_const 1)) ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    filter_upwards [hμ] with x hx
    have h0 := div_nonneg hx (zero_le_one.trans hT)
    rw [norm_of_nonneg (mul_nonneg hx (log_nonneg (le_add_of_nonneg_left h0)))]
    refine le_trans ?_ (mul_log_add_le_mul_log_add hx zero_le_one)
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (add_le_add_left (div_le_self hx hT) 1)) hx
  · filter_upwards with x
    have h : Tendsto (fun T : ℝ ↦ x / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((h.add_const 1).log (by simp)).const_mul x)

/-- Integrate the truncated representation of `x log x` against a finite measure. -/
private theorem integral_mul_log_eq (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (hlog : Integrable (fun x ↦ x * log x) μ) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun t ↦ ∫ x, t / (x + t) ∂μ) volume 0 T ∧
      ∫ x, x * log x ∂μ = (∫ t in 0..T, ∫ x, t / (x + t) ∂μ) - T * μ.real univ +
        log T * ∫ x, x ∂μ + ∫ x, x * log (x / T + 1) ∂μ := by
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
  have hid : Integrable (fun x : ℝ ↦ x) μ :=
    aestronglyMeasurable_id.integrable_of_integrable_mul_log hlog
  have hadd : Integrable (fun x ↦ x * log (x + T)) μ :=
    integrable_of_le_of_le (by fun_prop)
      (hμ.mono fun _ hx ↦ mul_log_le_mul_log_add hx hT.le)
      (hμ.mono fun _ hx ↦ mul_log_add_le_mul_log_add hx hT.le) hlog (hlog.add (integrable_const T))
  have hrem : ∫ x, x * log (x / T + 1) ∂μ = ∫ x, x * log (x + T) ∂μ - log T * ∫ x, x ∂μ := by
    rw [← integral_const_mul, ← integral_sub hadd (hid.const_mul _)]
    refine integral_congr_ae (hμ.mono fun x hx ↦ ?_)
    dsimp only
    rw [← div_self hT.ne', ← add_div, log_div (by positivity) hT.ne', mul_sub, mul_comm x (log T)]
  have hsub : Integrable (fun x ↦ T - x * log (x + T)) μ := (integrable_const T).sub hadd
  rw [hrem, intervalIntegral_integral_swap hprod, integral_congr_ae (hμ.mono fun x hx ↦
      integral_div_add_eq_sub_mul_log_add_mul_log hx hT.le),
    integral_add hsub hlog,
    integral_sub (integrable_const T) hadd, integral_const, smul_eq_mul]
  ring

/-- **Comparison of the means of `x log x` through resolvents.** Let `μ` and `ν` be finite measures
on `[0, ∞)` with the same mass and the same mean, both integrating `x log x`. If the mean of
`(x + t)⁻¹` under `μ` is at most its mean under `ν` for every `t > 0`, then the mean of `x log x`
under `μ` is at most its mean under `ν`. -/
theorem integral_mul_log_le_integral_mul_log_of_forall_integral_inv_add_le
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hμlog : Integrable (fun x ↦ x * log x) μ) (hνlog : Integrable (fun x ↦ x * log x) ν)
    (hmass : μ.real univ = ν.real univ) (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (h : ∀ t, 0 < t → ∫ x, (x + t)⁻¹ ∂μ ≤ ∫ x, (x + t)⁻¹ ∂ν) :
    ∫ x, x * log x ∂μ ≤ ∫ x, x * log x ∂ν := by
  have hlim := (tendsto_integral_mul_log_div_add_one hμ hμlog).const_sub (∫ x, x * log x ∂μ)
  have hlim' := (tendsto_integral_mul_log_div_add_one hν hνlog).const_sub (∫ x, x * log x ∂ν)
  rw [sub_zero] at hlim hlim'
  refine le_of_tendsto_of_tendsto hlim hlim' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  obtain ⟨hμi, hμe⟩ := integral_mul_log_eq hμ hμlog hT
  obtain ⟨hνi, hνe⟩ := integral_mul_log_eq hν hνlog hT
  have hle : ∫ t in 0..T, ∫ x, t / (x + t) ∂μ ≤ ∫ t in 0..T, ∫ x, t / (x + t) ∂ν := by
    refine intervalIntegral.integral_mono_on hT.le hμi hνi fun t ht ↦ ?_
    simp only [div_eq_mul_inv, integral_const_mul]
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · exact mul_le_mul_of_nonneg_left (h t ht0) ht0.le
  rw [hμe, hνe, hmass, hmean]
  linarith

end TauCeti
