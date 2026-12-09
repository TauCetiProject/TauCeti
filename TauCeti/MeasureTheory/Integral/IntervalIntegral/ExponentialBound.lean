/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integral bounds for products with exponential growth

The product of bounds growing like `exp(t s)` and `exp((x - t) s)` has the constant
exponential factor `exp(x s)` on `[0, x]`. The theorem
`TauCeti.norm_integral_mul_mul_le_of_exp_bounds` bounds the integral of two such complex-valued
functions multiplied by a bounded real weight. This is useful for integral equations whose
kernels have exponential growth.
-/

public section

open Set MeasureTheory

namespace TauCeti

/-- The integral of a product `Q w k` over `[0, x]`, where `Q` is bounded by `M`, `w` grows at
most like `A e^{ts}` and `k` at most like `B e^{(x - t)s}`, is at most `x M A B e^{xs}`. -/
theorem norm_integral_mul_mul_le_of_exp_bounds {Q : ℝ → ℝ} {w k : ℝ → ℂ}
    {x M A B s : ℝ} (hx : 0 ≤ x)
    (hQ : ∀ t ∈ Icc 0 x, |Q t| ≤ M) (hw : ∀ t ∈ Icc 0 x, ‖w t‖ ≤ A * Real.exp (t * s))
    (hk : ∀ t ∈ Icc 0 x, ‖k t‖ ≤ B * Real.exp ((x - t) * s)) :
    ‖∫ t in (0 : ℝ)..x, Q t * w t * k t‖ ≤ x * (M * A * B * Real.exp (x * s)) := by
  have hM : 0 ≤ M := (abs_nonneg (Q 0)).trans (hQ 0 ⟨le_rfl, hx⟩)
  have hA : 0 ≤ A := by
    have h := (norm_nonneg (w 0)).trans (hw 0 ⟨le_rfl, hx⟩)
    rwa [zero_mul, Real.exp_zero, mul_one] at h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (C := M * A * B * Real.exp (x * s)) (f := fun t ↦ (Q t : ℂ) * w t * k t) fun t ht ↦ ?_
  · rw [sub_zero, abs_of_nonneg hx] at h
    exact h.trans_eq (mul_comm _ _)
  rw [uIoc_of_le hx] at ht
  have ht' : t ∈ Icc 0 x := ⟨ht.1.le, ht.2⟩
  calc ‖(Q t : ℂ) * w t * k t‖
      = |Q t| * ‖w t‖ * ‖k t‖ := by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ M * (A * Real.exp (t * s)) * (B * Real.exp ((x - t) * s)) := by
        gcongr
        exacts [hQ t ht', hw t ht', hk t ht']
    _ = M * A * B * Real.exp (x * s) := by
        -- Split the exponent to apply `Real.exp_add` and combine the two exponential bounds.
        rw [show x * s = t * s + (x - t) * s by ring, Real.exp_add]
        ring

end TauCeti
