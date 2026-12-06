/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Squared tail bounds from polynomial decay

A function supported where a weight is large loses two powers of the weight in its
squared lower integral. A bounded integrable majorant for the weighted function gives
the bound without needing measurability of the function being estimated.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

/-- If `L ^ p * f` is bounded by `A` and `f` vanishes below the weight threshold `T`, then the
squared lower integral of `f` gains `T ^ (-2p)` at the cost of the uniform and integral bounds
on `A`. The bounds and the support condition need only hold almost everywhere. -/
theorem lintegral_sq_le_of_weighted_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f A : α → ℝ≥0∞} {L : α → ℝ≥0} {T a : ℝ≥0} {p : ℕ} (hT : T ≠ 0)
    (hcut : ∀ᵐ x ∂μ, f x ≠ 0 → T ≤ L x)
    (hdecay : ∀ᵐ x ∂μ, (L x : ℝ≥0∞) ^ p * f x ≤ A x)
    (hA : ∀ᵐ x ∂μ, A x ≤ a) :
    ∫⁻ x, f x ^ 2 ∂μ ≤ ((T⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (2 * p) * (a * ∫⁻ x, A x ∂μ) := by
  let c : ℝ≥0∞ := ((T⁻¹ : ℝ≥0) : ℝ≥0∞) ^ p
  have hc : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hcT : c * (T : ℝ≥0∞) ^ p = 1 := by
    rw [← mul_pow, ← ENNReal.coe_mul, inv_mul_cancel₀ hT, ENNReal.coe_one, one_pow]
  have hpoint : ∀ᵐ x ∂μ, f x ^ 2 ≤ (c ^ 2 * a) * A x := by
    filter_upwards [hcut, hdecay, hA] with x hcut hdecay hA
    by_cases hx : f x = 0
    · simp [hx]
    have hle : f x ≤ c * A x := calc
      f x = c * ((T : ℝ≥0∞) ^ p * f x) := by rw [← mul_assoc, hcT, one_mul]
      _ ≤ c * A x := by
        have hle' : (T : ℝ≥0∞) ^ p * f x ≤ (L x : ℝ≥0∞) ^ p * f x := by
          gcongr
          exact hcut hx
        gcongr
        exact hle'.trans hdecay
    calc
      f x ^ 2 ≤ (c * A x) * (c * a) := by rw [sq]; gcongr; exact hle.trans (by gcongr)
      _ = (c ^ 2 * a) * A x := by ring
  refine (lintegral_mono_ae hpoint).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top hc) ENNReal.coe_ne_top),
    mul_assoc, ← pow_mul, mul_comm p 2]

end MeasureTheory
