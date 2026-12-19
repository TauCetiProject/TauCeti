/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Chebyshev's integral inequality

Functions whose increments have the same sign almost everywhere have a nonnegative
integral correlation on a probability space.
-/

public section

namespace MeasureTheory

/-- Chebyshev's integral inequality under almost-everywhere comonotonicity of two copies. -/
theorem Integrable.integral_mul_integral_le_integral_mul_of_ae_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hc : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ (f x - f y) * (g x - g y)) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have hi : ∀ᵐ x ∂μ, f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x ≤
      f x * g x + ∫ y, f y * g y ∂μ := by
    filter_upwards [hc] with x hx
    have h := integral_mono_ae ((hg.const_mul (f x)).add (hf.mul_const (g x)))
      ((integrable_const (f x * g x)).add hfg)
      (by filter_upwards [hx] with y hy; nlinarith : ∀ᵐ y ∂μ,
        f x * g y + f y * g x ≤ f x * g x + f y * g y)
    simp only [Pi.add_apply] at h
    rw [integral_add (hg.const_mul _) (hf.mul_const _),
      integral_add (integrable_const _) hfg, integral_const_mul, integral_mul_const,
      integral_const] at h
    simpa using h
  have h := integral_mono_ae ((hf.mul_const _).add (hg.const_mul _))
    (hfg.add (integrable_const _)) hi
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.mul_const _) (hg.const_mul _), integral_add hfg (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const] at h
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  linarith


end MeasureTheory
