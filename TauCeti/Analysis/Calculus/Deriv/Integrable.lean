/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Integrability of ordinary derivatives

For a `K`-Lipschitz map `f : ℝ → F` vanishing on `[R, ∞)` with `0 ≤ R`, the weighted squared
derivative `r ↦ r ^ k * ‖deriv f r‖ ^ 2` (and `r ↦ r ^ k * (deriv f r) ^ 2` when `F = ℝ`)
is integrable on `(0, ∞)`. An a.e.-strongly measurable function differentiable at a point `x`
satisfies Dini's condition there: its difference quotient at `x` is integrable near `x`.

## Main results

* `LipschitzWith.integrableOn_pow_mul_norm_deriv_sq`: `Ioi 0`-integrability of
  `r ^ k * ‖deriv f r‖ ^ 2` for a Lipschitz map vanishing on `[R, ∞)`.
* `LipschitzWith.integrableOn_pow_mul_deriv_sq`: scalar version for `f : ℝ → ℝ`.
* `DifferentiableAt.exists_intervalIntegrable_inv_smul_sub`: Dini's condition at a point of
  differentiability.
-/

public section

open MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti

/-- For a `K`-Lipschitz map `f : ℝ → F` into a complete space vanishing on `[R, ∞)` with
`0 ≤ R`, the weighted squared derivative `r ↦ r ^ k * ‖deriv f r‖ ^ 2` is integrable on `(0, ∞)`. -/
theorem _root_.LipschitzWith.integrableOn_pow_mul_norm_deriv_sq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ} {K : ℝ≥0} {f : ℝ → F} (hf : LipschitzWith K f)
    {R : ℝ} (hR : 0 ≤ R) (hfR : ∀ r ≥ R, f r = 0) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) volume :=
    (continuous_pow k).aestronglyMeasurable.mul ((aestronglyMeasurable_deriv f volume).norm.pow 2)
  have hIoc : IntegrableOn (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) (Ioc 0 R) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.restrict (R ^ k * (K : ℝ) ^ 2) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (sq_nonneg _))]
    have hnorm : ‖deriv f r‖ ≤ K := norm_deriv_le_of_lipschitz hf
    exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 _)
      (sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg K.coe_nonneg]))
      (sq_nonneg _) (pow_nonneg hR _)
  have hIoi : IntegrableOn (fun r : ℝ ↦ r ^ k * ‖deriv f r‖ ^ 2) (Ioi R) := by
    refine integrableOn_zero.congr_fun (fun r (hr : R < r) ↦ ?_) measurableSet_Ioi
    have h0 : f =ᶠ[𝓝 r] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun x hx ↦ hfR x hx.le
    simp [h0.deriv_eq]
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact hIoc.union hIoi

/-- For a `K`-Lipschitz real function `f : ℝ → ℝ` vanishing on `[R, ∞)` with `0 ≤ R`, the
weighted squared derivative `r ↦ r ^ k * (deriv f r) ^ 2` is integrable on `(0, ∞)`. -/
theorem _root_.LipschitzWith.integrableOn_pow_mul_deriv_sq {k : ℕ} {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) {R : ℝ} (hR : 0 ≤ R) (hfR : ∀ r ≥ R, f r = 0) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (deriv f r) ^ 2) (Ioi 0) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    hf.integrableOn_pow_mul_norm_deriv_sq (k := k) hR hfR

/-- **Dini's condition at a point of differentiability.** If `f : ℝ → E` is a.e. strongly
measurable and differentiable at `x`, then the difference quotient `v ↦ v⁻¹ • (f (x - v) - f x)`
is integrable on `[-δ, δ]` for some `δ > 0`; it is bounded there. -/
theorem _root_.DifferentiableAt.exists_intervalIntegrable_inv_smul_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hm : AEStronglyMeasurable f volume) :
    ∃ δ > 0, IntervalIntegrable (fun v : ℝ ↦ v⁻¹ • (f (x - v) - f x)) volume (-δ) δ := by
  obtain ⟨C, -, hC⟩ := hf.hasDerivAt.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hC.bound
  refine ⟨ε / 2, by positivity, ?_⟩
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := max C 0)
    ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne ?_ ?_
  · exact measurable_inv.aestronglyMeasurable.smul ((hm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).sub
      aestronglyMeasurable_const)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hv' : |v| ≤ ε / 2 := by
      have := uIoc_subset_uIcc hv
      rw [uIcc_of_le (by linarith)] at this
      exact abs_le.mpr ⟨this.1, this.2⟩
    have hsub : x - v - x = -v := by ring
    have hb := hball (y := x - v) (by rw [Real.dist_eq, hsub, abs_neg]; linarith)
    rw [hsub, norm_neg, Real.norm_eq_abs] at hb
    rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr hv0), mul_comm |v|]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

end TauCeti
