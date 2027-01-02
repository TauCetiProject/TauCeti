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

If a real phase is a.e. measurable for `μ.restrict S` and varies by at most `π / 3` from a
fixed value on `S`, the integral of its complex exponential has norm at least `μ.real S / 2`.

## Main results

* `TauCeti.measureReal_div_two_le_norm_setIntegral_exp_mul_I`: the lower bound.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory

/-- If a real phase `φ` that is a.e. measurable for `μ.restrict S` differs from `φ₀` by at most
`π / 3` on `S`, then `‖∫ x in S, exp (φ x * I) ∂μ‖ ≥ μ.real S / 2`. -/
theorem measureReal_div_two_le_norm_setIntegral_exp_mul_I {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {φ : α → ℝ}
    (hφ : AEMeasurable φ (μ.restrict S)) {φ₀ : ℝ} (h : ∀ x ∈ S, |φ x - φ₀| ≤ Real.pi / 3) :
    μ.real S / 2 ≤ ‖∫ x in S, Complex.exp ((φ x : ℂ) * Complex.I) ∂μ‖ := by
  rcases eq_or_ne (μ S) ⊤ with htop | hfin
  · simp [measureReal_def, htop]
  set u : ℂ := Complex.exp (((-φ₀ : ℝ) : ℂ) * Complex.I)
  set F := fun x : α ↦ Complex.exp ((φ x : ℂ) * Complex.I)
  have hF : AEMeasurable F (μ.restrict S) := by
    exact (by fun_prop : Measurable fun t : ℝ ↦
      Complex.exp ((t : ℂ) * Complex.I)).comp_aemeasurable hφ
  have hc : AEMeasurable (fun x ↦ Real.cos (φ x - φ₀)) (μ.restrict S) :=
    (by fun_prop : Measurable fun t : ℝ ↦ Real.cos (t - φ₀)).comp_aemeasurable hφ
  have hG : IntegrableOn F S μ :=
    IntegrableOn.of_bound hfin.lt_top hF.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hcos : IntegrableOn (fun x : α ↦ Real.cos (φ x - φ₀)) S μ :=
    IntegrableOn.of_bound hfin.lt_top hc.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa using Real.abs_cos_le_one _)
  have hre : ∀ x : α, (u * F x).re = Real.cos (φ x - φ₀) := by
    intro x
    dsimp only [u, F]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  have hcos_ge : ∀ᵐ x ∂μ.restrict S, (1 / 2 : ℝ) ≤ Real.cos (φ x - φ₀) :=
    (ae_restrict_iff₀ (hc.nullMeasurableSet_preimage measurableSet_Ici)).2 <|
      ae_of_all _ fun x hx ↦ by
        rw [Set.mem_Ici]
        simpa only [one_div] using two_inv_le_cos_of_abs_le (h x hx)
  calc μ.real S / 2 = ∫ _ in S, (1 / 2 : ℝ) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
        ring
    _ ≤ ∫ x in S, Real.cos (φ x - φ₀) ∂μ :=
        integral_mono_ae (integrableOn_const hfin) hcos hcos_ge
    _ = (u * ∫ x in S, F x ∂μ).re := by
        rw [← integral_const_mul, ← RCLike.re_to_complex, ← integral_re (hG.const_mul u)]
        simp_rw [RCLike.re_to_complex, hre]
    _ ≤ ‖u * ∫ x in S, F x ∂μ‖ := Complex.re_le_norm _
    _ = ‖∫ x in S, F x ∂μ‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end TauCeti
