/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Real.Sqrt

/-!
# Weighted square-root approximation on an interval

Replacing `√q` by `√(q + ε²)` in an integral against a nonnegative weight increases the
integral by at most `ε` times the integral of the weight.

Formalization references: https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

open MeasureTheory Set

public section

namespace TauCeti

namespace intervalIntegral

/-- The error from integrating `√(q + ε²)` instead of `√q` against a nonnegative weight `v`
lies between zero and `ε` times the integral of `v`. -/
theorem integral_sqrt_mul_bounds {μ : Measure ℝ} {q v : ℝ → ℝ} {a b ε : ℝ}
    (hab : a ≤ b) (hε : 0 ≤ ε) (hq : ContinuousOn q (Icc a b))
    (hv : IntervalIntegrable v μ a b) (hv₀ : ∀ᵐ x ∂μ.restrict (Icc a b), 0 ≤ v x) :
    (∫ x in a..b, √(q x) * v x ∂μ) ≤ (∫ x in a..b, √(q x + ε ^ 2) * v x ∂μ) ∧
    (∫ x in a..b, √(q x + ε ^ 2) * v x ∂μ) ≤
      (∫ x in a..b, √(q x) * v x ∂μ) + ε * ∫ x in a..b, v x ∂μ := by
  have hT : IntervalIntegrable (fun x ↦ √(q x) * v x) μ a b :=
    hv.continuousOn_mul (uIcc_of_le hab ▸ hq.sqrt)
  have hR : IntervalIntegrable (fun x ↦ √(q x + ε ^ 2) * v x) μ a b :=
    hv.continuousOn_mul (uIcc_of_le hab ▸ (hq.add continuousOn_const).sqrt)
  have hV := hv.const_mul ε
  refine ⟨intervalIntegral.integral_mono_ae_restrict hab hT hR ?_, ?_⟩
  · filter_upwards [hv₀] with x hx
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))) hx
  · calc
      _ ≤ ∫ x in a..b, √(q x) * v x + ε * v x ∂μ := by
        apply intervalIntegral.integral_mono_ae_restrict hab hR (hT.add hV)
        filter_upwards [hv₀] with x hx
        have h := Real.sqrt_add_le_add_sqrt (q x) (ε ^ 2)
        rw [Real.sqrt_sq hε] at h
        simpa only [add_mul] using
          mul_le_mul_of_nonneg_right h hx
      _ = _ := by rw [intervalIntegral.integral_add hT hV, intervalIntegral.integral_const_mul]

end intervalIntegral

end TauCeti
