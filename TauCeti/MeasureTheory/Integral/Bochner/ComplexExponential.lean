/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lower bounds for integrals of complex exponentials

If a real phase varies by at most `π / 3` from a fixed value on a measurable set of finite measure,
the integral of its complex exponential has norm at least half the measure of the set.

## Main results

* `TauCeti.measureReal_div_two_le_norm_setIntegral_exp_mul_I`: the lower bound.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory

/-- If a measurable real phase `φ` differs from `φ₀` by at most `π / 3` on a measurable set `S` of
finite measure, then `‖∫ x in S, exp (φ x * I) ∂μ‖ ≥ μ.real S / 2`. -/
theorem measureReal_div_two_le_norm_setIntegral_exp_mul_I {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) {φ : α → ℝ}
    (hφ : Measurable φ) {φ₀ : ℝ} (h : ∀ x ∈ S, |φ x - φ₀| ≤ Real.pi / 3) :
    μ.real S / 2 ≤ ‖∫ x in S, Complex.exp ((φ x : ℂ) * Complex.I) ∂μ‖ := by
  set u : ℂ := Complex.exp (((-φ₀ : ℝ) : ℂ) * Complex.I)
  set F := fun x : α ↦ Complex.exp ((φ x : ℂ) * Complex.I)
  have hG : IntegrableOn F S μ :=
    IntegrableOn.of_bound hfin.lt_top (by dsimp [F]; fun_prop) 1
      (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hcos : IntegrableOn (fun x : α ↦ Real.cos (φ x - φ₀)) S μ :=
    IntegrableOn.of_bound hfin.lt_top (by fun_prop) 1
      (ae_of_all _ fun x ↦ by simpa using Real.abs_cos_le_one _)
  have hre : ∀ x : α, (u * F x).re = Real.cos (φ x - φ₀) := by
    intro x
    dsimp only [u, F]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  have hcos_ge : ∀ x ∈ S, (1 / 2 : ℝ) ≤ Real.cos (φ x - φ₀) := by
    intro x hx
    simpa only [one_div] using two_inv_le_cos_of_abs_le (h x hx)
  calc μ.real S / 2 = μ.real S • (1 / 2 : ℝ) := by
        rw [smul_eq_mul]
        ring
    _ ≤ ∫ x in S, Real.cos (φ x - φ₀) ∂μ :=
        setIntegral_ge_of_const_le hS hfin hcos_ge hcos
    _ = (u * ∫ x in S, F x ∂μ).re := by
        rw [← integral_const_mul, ← RCLike.re_to_complex, ← integral_re (hG.const_mul u)]
        simp_rw [RCLike.re_to_complex, hre]
    _ ≤ ‖u * ∫ x in S, F x ∂μ‖ := Complex.re_le_norm _
    _ = ‖∫ x in S, F x ∂μ‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end TauCeti
