/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Exponential moments from bounded support

For a real function `X` that is a.e. measurable and bounded above almost everywhere,
multiplication by `exp (t * X)` preserves integrability at every nonnegative rate `t`.

If a measure is concentrated, up to a null set, on a closed ball `‖x‖ ≤ R` centred at the origin,
then the exponential weight `exp (a * ‖x‖)` is essentially bounded by `exp (|a| * R)`, so
multiplying an integrable function by it preserves integrability, for every rate `a : ℝ`.

## Main results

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
  refine (integrable_const (|c| * exp c + exp (-1))).mono' (hf.mul hf.exp).aestronglyMeasurable ?_
  filter_upwards [hc] with x hx
  have hn : 0 ≤ |c| * exp c := by positivity
  rw [norm_eq_abs, abs_le]
  have h := mul_exp_neg_le_exp_neg_one (-f x)
  rw [neg_neg] at h
  refine ⟨by linarith, ?_⟩
  have := exp_pos (-1)
  rcases le_total (f x) 0 with h₀ | -
  · linarith [mul_nonpos_of_nonpos_of_nonneg h₀ (exp_pos (f x)).le]
  · linarith [mul_le_mul (hx.trans (le_abs_self c)) (exp_le_exp.2 hx) (exp_pos _).le
      (abs_nonneg c)]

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
