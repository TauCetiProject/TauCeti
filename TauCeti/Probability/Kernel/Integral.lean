/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Kernel.Finite
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Integration against kernels

Integrals against a finite slice of a kernel can be recovered from integrals against its
normalization by multiplying by one plus the slice's total mass. Only the chosen slice needs
to be finite; the kernel need not have uniformly bounded masses or even be s-finite.
These identities let finite-kernel integration results apply to individually finite slices.

For a finite kernel `κ`, the integral over any slice of a function bounded by `c` is bounded by
`κ.bound * c`, uniformly in the slice (`ProbabilityTheory.Kernel.norm_integral_le_bound_mul`).

For an s-finite kernel, the integrals of a jointly measurable function over the sections of a
measurable set of the product depend measurably on the point
(`Measurable.setLIntegral_kernel_prodMk_right`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Recover a nonnegative integral from the normalized kernel at a finite slice. -/
theorem lintegral_eq_mul_normalize (κ : Kernel α β) {a : α} (ha : κ a univ ≠ ∞)
    (f : β → ℝ≥0∞) :
    ∫⁻ x, f x ∂κ a = (1 + κ a univ) * ∫⁻ x, f x ∂κ.normalize a := by
  rw [normalize_apply, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp [ha]), one_mul]

/-- Recover a Bochner integral from the normalized kernel at a finite slice.
No integrability or completeness assumption is needed. -/
theorem integral_eq_smul_normalize {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : Kernel α β) {a : α} (ha : κ a univ ≠ ∞) (f : β → F) :
    ∫ x, f x ∂κ a = (1 + κ a univ).toReal • ∫ x, f x ∂κ.normalize a := by
  have h0 : (1 + κ a univ).toReal ≠ 0 := (ENNReal.toReal_pos (by simp) (by simp [ha])).ne'
  rw [normalize_apply, integral_smul_measure, ENNReal.toReal_inv, smul_smul,
    mul_inv_cancel₀ h0, one_smul]

/-- The integral against `κ a` of a function almost everywhere bounded by `c` is bounded by
`κ.bound * c`, which does not depend on `a`. -/
theorem norm_integral_le_bound_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : Kernel α β) [IsFiniteKernel κ] {a : α} {f : β → F} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ᵐ x ∂κ a, ‖f x‖ ≤ c) : ‖∫ x, f x ∂κ a‖ ≤ κ.bound.toReal * c := by
  refine (norm_integral_le_of_norm_le_const hf).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono κ.bound_ne_top (κ.measure_le_bound a univ)) hc

/-- The integrals of a jointly measurable function `f` over the sections of a measurable set `D`,
against an s-finite kernel `κ`, depend measurably on the point `a`. Mathlib's
`Measurable.setLIntegral_kernel_prod_left` is the case of a set which does not depend on `a`. -/
theorem _root_.Measurable.setLIntegral_kernel_prodMk_right {κ : Kernel α β} [IsSFiniteKernel κ]
    {f : β × α → ℝ≥0∞} (hf : Measurable f) {D : Set (β × α)} (hD : MeasurableSet D) :
    Measurable fun a ↦ ∫⁻ b in {b | (b, a) ∈ D}, f (b, a) ∂κ a := by
  have h (a : α) : ∫⁻ b in {b | (b, a) ∈ D}, f (b, a) ∂κ a = ∫⁻ b, D.indicator f (b, a) ∂κ a := by
    have hDa : MeasurableSet {b | (b, a) ∈ D} := measurable_prodMk_right hD
    rw [← lintegral_indicator hDa]
    exact lintegral_congr fun _ ↦ indicator_comp_right (s := D) (g := f) fun b ↦ (b, a)
  simpa only [h] using (hf.indicator hD).lintegral_kernel_prod_left' (κ := κ)

end ProbabilityTheory.Kernel
