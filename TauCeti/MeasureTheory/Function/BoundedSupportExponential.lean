/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Exponential moments from bounded support

For a real function `X` that is a.e. measurable and bounded above almost everywhere,
multiplication by `exp (t * X)` preserves integrability at every nonnegative rate `t`.

If a measure is concentrated, up to a null set, on a closed ball `‖x‖ ≤ R` centred at the origin,
then the exponential weight `exp (a * ‖x‖)` is essentially bounded by `exp (|a| * R)`, so
multiplying an integrable function by it preserves integrability, for every rate `a : ℝ`.

Exponentials of indicators of upper tails serve as test functions in entropy duality.

## Main results

* `MeasureTheory.norm_exp_indicator_le` bounds the exponential of `L` times an indicator
  by `exp |L|`.
* `MeasureTheory.integrable_exp_indicator` gives integrability of this weight for a measurable
  set under a finite measure.
* `MeasureTheory.tendsto_integral_exp_indicator_Ioi` shows that its integral over a finite
  measure tends to the total mass as the upper-tail threshold tends to infinity.
* `MeasureTheory.integrable_mul_exp_self_of_ae_le` gives integrability of `f exp f` under a
  finite measure when `f` is bounded above almost everywhere.
* `MeasureTheory.Integrable.mul_exp_of_ae_le` gives the one-sided result for real functions.
* `MeasureTheory.Integrable.exp_norm_smul_of_ae_norm_le`: the statement for a seminormed group
  domain and a scalar weight in any `RCLike` field.
* `MeasureTheory.Integrable.exp_abs_smul_of_ae_abs_le`: the real-line form, with `|x|` in place
  of `‖x‖`. For instance, it applies to measures supported on `[-1, 1]` such as the Chebyshev
  measure.
-/

public section

namespace MeasureTheory

/-- If `X` is a.e. measurable and bounded above a.e., multiplying an integrable function by
`exp (t * X)` preserves integrability for every `t ≥ 0`. -/
theorem Integrable.mul_exp_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f X : Ω → ℝ} {b t : ℝ} (hf : Integrable f μ) (hX : AEMeasurable X μ)
    (hb : ∀ᵐ x ∂μ, X x ≤ b) (ht : 0 ≤ t) :
    Integrable (fun x ↦ f x * Real.exp (t * X x)) μ := by
  refine hf.mul_bdd (c := Real.exp (t * b)) (by fun_prop) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx ht)

open Real in
/-- Under a finite measure, `f exp f` is integrable when `f` is almost everywhere bounded above.
No lower bound on `f` is needed. -/
theorem integrable_mul_exp_self_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} [IsFiniteMeasure μ] (hf : AEMeasurable f μ) {c : ℝ}
    (hc : ∀ᵐ x ∂μ, f x ≤ c) : Integrable (fun x ↦ f x * exp (f x)) μ := by
  simpa only [pow_one, one_mul] using
    ProbabilityTheory.integrable_pow_mul_exp_of_integrable_exp_mul (v := 1) one_ne_zero
      (ProbabilityTheory.integrable_exp_mul_of_le _ c (by norm_num) hf hc)
      (ProbabilityTheory.integrable_exp_mul_of_le _ c (by norm_num) hf hc) 1

section

open Real Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}

/-- An exponential step of height `L` is bounded by `exp |L|`. -/
theorem norm_exp_indicator_le {α : Type*} (L : ℝ) (s : Set α) (u : α) :
    ‖exp (s.indicator (fun _ ↦ L) u)‖ ≤ exp |L| := by
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.2 ((le_norm_self _).trans ((norm_indicator_le_norm_self _ _).trans_eq
    (Real.norm_eq_abs _)))

/-- Under a finite measure, `x ↦ exp (L · 1_s(f x))` is integrable for a.e. measurable `f`
and measurable `s`. -/
theorem integrable_exp_indicator {α : Type*} [MeasurableSpace α] {f : Ω → α} {s : Set α}
    [IsFiniteMeasure μ] (hf : AEMeasurable f μ) (hs : MeasurableSet s) (L : ℝ) :
    Integrable (fun x ↦ exp (s.indicator (fun _ ↦ L) (f x))) μ :=
  (integrable_const (exp |L|)).mono'
    ((measurable_const.indicator hs).exp.comp_aemeasurable hf
    |>.aestronglyMeasurable) (.of_forall fun x ↦ norm_exp_indicator_le L s (f x))

/-- For a finite measure `μ` and a.e. measurable `f`, the integral of
`x ↦ exp (L · 1_{f x > k})` tends to `μ.real Set.univ` as `k → ∞`. -/
theorem tendsto_integral_exp_indicator_Ioi [IsFiniteMeasure μ] (hf : AEMeasurable f μ)
    (L : ℝ) :
    Tendsto (fun k : ℝ ↦ ∫ x, exp ((Set.Ioi k).indicator (fun _ ↦ L) (f x)) ∂μ)
      atTop (𝓝 (μ.real Set.univ)) := by
  rw [← show ∫ _ : Ω, (1 : ℝ) ∂μ = μ.real Set.univ by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ exp |L|)
    (.of_forall fun k ↦
      (integrable_exp_indicator hf (measurableSet_Ioi (a := k)) L).aestronglyMeasurable)
    (.of_forall fun k ↦ .of_forall fun x ↦ norm_exp_indicator_le L (Set.Ioi k) (f x))
    (integrable_const _)
    (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (f x)] with k hk
  rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hk), exp_zero]

end

variable {α 𝕜 β : Type*} [SeminormedAddGroup α] [MeasurableSpace α] [OpensMeasurableSpace α]
variable [RCLike 𝕜] [NormedAddCommGroup β] [Module 𝕜 β] [IsBoundedSMul 𝕜 β]
variable {μ : Measure α} {g : α → β}

/-- Multiplication by `exp (a * ‖x‖)` preserves integrability on a measure that is essentially
supported in the closed ball of radius `R` centred at the origin. -/
theorem Integrable.exp_norm_smul_of_ae_norm_le (hg : Integrable g μ) (a R : ℝ)
    (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) :
    Integrable (fun x : α => (Real.exp (a * ‖x‖) : 𝕜) • g x) μ := by
  refine hg.bdd_smul (Real.exp (|a| * R)) (by fun_prop) ?_
  filter_upwards [hR] with x hx
  rw [RCLike.norm_ofReal, Real.abs_exp, Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg x)).trans (by gcongr)

/-- Real-line version of `Integrable.exp_norm_smul_of_ae_norm_le`, stated with `|x|`. -/
theorem Integrable.exp_abs_smul_of_ae_abs_le {μ : Measure ℝ} {g : ℝ → β}
    (hg : Integrable g μ) (a R : ℝ) (hR : ∀ᵐ x ∂μ, |x| ≤ R) :
    Integrable (fun x : ℝ => (Real.exp (a * |x|) : 𝕜) • g x) μ := by
  simpa only [Real.norm_eq_abs] using
    hg.exp_norm_smul_of_ae_norm_le (𝕜 := 𝕜) a R (by simpa only [Real.norm_eq_abs] using hR)

end MeasureTheory
