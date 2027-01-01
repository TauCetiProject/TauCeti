/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Entropy.Duality

/-!
# Entropy and the second moment

The entropy of a nonnegative square-integrable function `g` is at most
`(∫ g) * log ((∫ g ^ 2) / (∫ g) ^ 2)`. For a probability density `g` this compares the relative
entropy with the Rényi divergence of order `2`. Together with the entropy inequality it bounds
`∫ W * g` by the exponential integral of `W` and the first two moments of `g`.

## Main results

* `MeasureTheory.MemLp.integrable_mul_log`: `f log f` is integrable for `f ∈ L²` of a finite
  measure.
* `MeasureTheory.Measure.entropy_le_integral_mul_log_integral_sq_div`: the bound on the entropy.
* `MeasureTheory.Measure.integral_mul_le_integral_mul_log_integral_exp_mul`:
  `∫ W g ≤ (∫ g) log ((∫ exp W) (∫ g²) / (∫ g)²)`.
-/

public section

open Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- On a finite measure space, `f log f` is integrable for every square-integrable `f`. -/
theorem MemLp.integrable_mul_log {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun x ↦ f x * log (f x)) μ :=
  ((integrable_const (1 : ℝ)).add hf.integrable_sq).mono'
    (continuous_mul_log.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun x ↦ abs_mul_log_le_one_add_sq (f x))

namespace Measure

/-- The entropy of a nonnegative square-integrable function is at most
`(∫ g) * log ((∫ g ^ 2) / (∫ g) ^ 2)`. -/
theorem entropy_le_integral_mul_log_integral_sq_div (μ : Measure α) [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hg2 : MemLp g 2 μ) :
    entropy μ g ≤ (∫ x, g x ∂μ) * log ((∫ x, g x ^ 2 ∂μ) / (∫ x, g x ∂μ) ^ 2) := by
  have hgi : Integrable g μ := hg2.integrable one_le_two
  rcases (integral_nonneg_of_ae hg).eq_or_lt with hm | hm
  · have h0 : entropy μ g = entropy μ fun _ ↦ 0 :=
      entropy_congr_ae μ ((integral_eq_zero_iff_of_nonneg_ae hg hgi).1 hm.symm)
    rw [h0, entropy_zero, ← hm, zero_mul]
  set m := ∫ x, g x ∂μ with hm_def
  set E := ∫ x, g x ^ 2 ∂μ with hE_def
  have hE : 0 < E := hg2.integral_sq_pos_of_integral_ne_zero hm.ne'
  -- Integrate the tangent line bound `log y ≤ (m / E) y - log (m / E) - 1` at `y = g x`.
  have hpt : ∀ᵐ x ∂μ, g x * log (g x) ≤ m / E * g x ^ 2 - (log (m / E) + 1) * g x := by
    filter_upwards [hg] with x hx
    rcases (show 0 ≤ g x from hx).eq_or_lt with h0 | h0
    · simp [← h0]
    · linarith [mul_le_mul_of_nonneg_left (log_le_mul_sub_log_sub_one h0 (div_pos hm hE)) h0.le]
  have h := integral_mono_ae hg2.integrable_mul_log
    (Integrable.sub (f := fun x ↦ m / E * g x ^ 2) (g := fun x ↦ (log (m / E) + 1) * g x)
      (hg2.integrable_sq.const_mul _) (hgi.const_mul _)) hpt
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hg2.integrable_sq.const_mul _) (hgi.const_mul _), integral_const_mul,
    integral_const_mul, ← hm_def, ← hE_def, div_mul_cancel₀ _ hE.ne', log_div hm.ne' hE.ne'] at h
  rw [entropy_def, ← hm_def, log_div hE.ne' (by positivity), log_pow]
  push_cast
  linarith

/-- **The entropy inequality with second moments.** For a nonnegative square-integrable `g` and
every `W` with `exp W` and `W g` integrable,
`∫ W g ≤ (∫ g) * log ((∫ exp W) * (∫ g ^ 2) / (∫ g) ^ 2)`. -/
theorem integral_mul_le_integral_mul_log_integral_exp_mul (μ : Measure α) [IsFiniteMeasure μ]
    {g W : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hg2 : MemLp g 2 μ)
    (hW : Integrable (fun x ↦ exp (W x)) μ) (hWg : Integrable (fun x ↦ W x * g x) μ) :
    ∫ x, W x * g x ∂μ ≤
      (∫ x, g x ∂μ) *
        log ((∫ x, exp (W x) ∂μ) * (∫ x, g x ^ 2 ∂μ) / (∫ x, g x ∂μ) ^ 2) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hgi : Integrable g μ := hg2.integrable one_le_two
  have h := (integral_mul_le_entropy_add_mul_log_integral_exp μ hg hgi
    hg2.integrable_mul_log hW hWg).trans
    (add_le_add_left (entropy_le_integral_mul_log_integral_sq_div μ hg hg2) _)
  rcases eq_or_ne (∫ x, g x ∂μ) 0 with hm | hm
  · simpa [hm] using h
  have hE := (hg2.integral_sq_pos_of_integral_ne_zero hm).ne'
  rw [mul_div_assoc, log_mul (integral_exp_pos hW).ne' (div_ne_zero hE (pow_ne_zero 2 hm))]
  linarith

end Measure

end MeasureTheory
