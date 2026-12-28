/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Lower powers of a function with an integrable power

Against a finite measure, if a power `f ^ N` of an almost everywhere nonnegative real function is
integrable, then so are the powers `(c * f) ^ K` for `K ≤ N` and every real `c`. This is
`MeasureTheory.integrable_norm_pow_of_le` for real functions. The measurability of `f` need not be
assumed: for `N ≠ 0`, it follows from that of `f ^ N`.

## Main result

* `MeasureTheory.Integrable.const_mul_pow_of_le`.
-/

public section

namespace MeasureTheory

/-- **Lower moments of a multiple.** Against a finite measure, if a power `f ^ N` of an almost
everywhere nonnegative real function is integrable, then so is `(c * f) ^ K` for every `K ≤ N` and
every real `c`. -/
theorem Integrable.const_mul_pow_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {N : ℕ} (h : Integrable (fun x ↦ f x ^ N) μ) (hf : 0 ≤ᵐ[μ] f)
    {K : ℕ} (hK : K ≤ N) (c : ℝ) : Integrable (fun x ↦ (c * f x) ^ K) μ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Nat.le_zero.1 hK]
  have hm : AEMeasurable f μ := (h.aemeasurable.pow_const (N : ℝ)⁻¹).congr <| by
    filter_upwards [hf] with x hx using Real.pow_rpow_inv_natCast hx hN
  have hnorm (k : ℕ) : (fun x ↦ ‖f x‖ ^ k) =ᵐ[μ] fun x ↦ f x ^ k := by
    filter_upwards [hf] with x hx using by rw [Real.norm_of_nonneg hx]
  have hlow := (integrable_norm_pow_of_le hm.aestronglyMeasurable hK (h.congr (hnorm N).symm)).congr
    (hnorm K)
  simpa only [mul_pow] using hlow.const_mul (c ^ K)

end MeasureTheory
