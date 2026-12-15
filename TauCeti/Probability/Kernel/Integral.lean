/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
public import TauCeti.Probability.Kernel.Finite

/-!
# Integration and kernel normalization

Integrals against a finite slice of a kernel can be recovered from integrals against its
normalization by multiplying by one plus the slice's total mass. Only the chosen slice needs
to be finite; the kernel need not have uniformly bounded masses or even be s-finite.
These identities let finite-kernel integration results apply to individually finite slices.

The integral of a bounded function against a finite kernel is integrable in the base point, for
every finite measure (`ProbabilityTheory.Kernel.integrable_integral_of_norm_le`).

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

/-- The integrals `∫ x, f x ∂κ a` of a bounded strongly measurable function against a finite
kernel `κ` are integrable in `a` against every finite measure. -/
theorem integrable_integral_of_norm_le {α β F : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : Kernel α β) [IsFiniteKernel κ] (ν : Measure α) [IsFiniteMeasure ν] {f : β → F}
    (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun a ↦ ∫ x, f x ∂κ a) ν := by
  refine Integrable.of_bound hf.integral_kernel.aestronglyMeasurable (|C| * κ.bound.toReal)
    (ae_of_all _ fun a ↦ ?_)
  refine (norm_integral_le_of_norm_le_const (C := |C|)
    (ae_of_all _ fun x ↦ (hC x).trans (le_abs_self C))).trans ?_
  gcongr
  exact ENNReal.toReal_mono κ.bound_ne_top (κ.measure_le_bound a univ)

end ProbabilityTheory.Kernel
