/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Kernel.Finite
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Integration against kernels

Integrals against a finite slice of a kernel can be recovered from integrals against its
normalization by multiplying by one plus the slice's total mass. Only the chosen slice needs
to be finite; the kernel need not have uniformly bounded masses or even be s-finite.
These identities let finite-kernel integration results apply to individually finite slices.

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

variable {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- Integration by parts for two s-finite kernels on a linear order with measurable comparison.
The closed and open rays count each ordered pair exactly once. -/
theorem lintegral_measure_Iic_add_lintegral_measure_Iio [LinearOrder ι]
    (M N : Kernel Ω ι) [IsSFiniteKernel M] [IsSFiniteKernel N]
    (hA : MeasurableSet {p : ι × ι | p.2 ≤ p.1}) :
    ∫⁻ ω, ∫⁻ s, N ω (Iic s) ∂M ω ∂P + ∫⁻ ω, ∫⁻ s, M ω (Iio s) ∂N ω ∂P =
      ∫⁻ ω, M ω univ * N ω univ ∂P := by
  have hc (ω : Ω) : ∫⁻ s, N ω (Iic s) ∂M ω = (M ×ₖ N) ω {p | p.2 ≤ p.1} := by
    rw [prod_apply, Measure.prod_apply hA]
    simp [preimage_ofPred_eq, Iic_def]
  have ho (ω : Ω) : ∫⁻ s, M ω (Iio s) ∂N ω = (M ×ₖ N) ω {p | p.2 ≤ p.1}ᶜ := by
    rw [prod_apply, Measure.prod_apply_symm hA.compl]
    simp [compl_ofPred, preimage_ofPred_eq, Iio_def]
  simp only [hc, ho]
  rw [← lintegral_add_left (Kernel.measurable_coe _ hA)]
  simp only [measure_add_measure_compl hA, prod_apply, ← univ_prod_univ, Measure.prod_prod]

end ProbabilityTheory.Kernel

namespace TauCeti

variable {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω] {P : Measure Ω}
  {κ : Ω → Measure ι} {A : Set ι} {D : Set (ι × Ω)}

/-- Integrating against almost sure restrictions to sections of `D` within `A` amounts to
integrating with an indicator on `A`. The sections need only be measurable almost surely and
the integrands need only agree almost everywhere for the restricted measures. -/
theorem lintegral_lintegral_eq_of_restrict {K : Ω → Measure ι}
    (hD : ∀ᵐ ω ∂P, MeasurableSet {s | (s, ω) ∈ D})
    (hK : ∀ᵐ ω ∂P, K ω = (κ ω).restrict ({s | (s, ω) ∈ D} ∩ A)) {V : ι × Ω → ℝ≥0∞}
    {W : Ω → ι → ℝ≥0∞} (hW : ∀ᵐ ω ∂P, W ω =ᵐ[K ω] fun s ↦ V (s, ω)) :
    ∫⁻ ω, ∫⁻ s, W ω s ∂K ω ∂P = ∫⁻ ω, ∫⁻ s in A, D.indicator V (s, ω) ∂κ ω ∂P := by
  refine lintegral_congr_ae ?_
  filter_upwards [hD, hK, hW] with ω hDω hω hWω
  rw [lintegral_congr_ae hWω, hω, ← Measure.restrict_restrict hDω, ← lintegral_indicator hDω]
  exact lintegral_congr fun _ ↦ indicator_comp_right (s := D) (g := V) fun s ↦ (s, ω)

/-- Expected mass of almost surely measurable sections within `A` as an indicator integral. -/
theorem lintegral_measure_eq (κ : Ω → Measure ι)
    (hD : ∀ᵐ ω ∂P, MeasurableSet {s | (s, ω) ∈ D}) :
    ∫⁻ ω, ∫⁻ s in A, D.indicator 1 (s, ω) ∂κ ω ∂P =
      ∫⁻ ω, κ ω ({s | (s, ω) ∈ D} ∩ A) ∂P := by
  rw [← lintegral_lintegral_eq_of_restrict (κ := κ) (A := A) (W := fun _ _ ↦ 1) hD
    (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ Filter.EventuallyEq.rfl)]
  simp

end TauCeti
