/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.Kernel.Finite

/-!
# Integration and kernel normalization

Integrals against a finite slice of a kernel can be recovered from integrals against its
normalization by multiplying by one plus the slice's total mass. Only the chosen slice needs
to be finite; the kernel need not have uniformly bounded masses or even be s-finite.
These identities let finite-kernel integration results apply to individually finite slices.

For a finite kernel `κ` and a measurable set `s`, the real mass `(κ ∘ₘ μ).real s` of the
composition is the Bochner integral `∫ x, (κ x s).toReal ∂μ`. For a Markov kernel
`ψ : Kernel α Bool`, the masses `(ψ ∘ₘ P).real {true} + (ψ ∘ₘ Q).real {false}` are the integrals
`∫ (ψ x {true}).toReal dP + ∫ (1 - (ψ x {true}).toReal) dQ`
(`ProbabilityTheory.Kernel.measureReal_comp_true_add_measureReal_comp_false`).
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

/-- For a finite kernel `κ` and a measurable set `s`, the real mass of `s` under the composition
`κ ∘ₘ μ` is the integral `∫ x, (κ x s).toReal ∂μ`. -/
theorem measureReal_comp_eq_integral (κ : Kernel α β) [IsFiniteKernel κ] (μ : Measure α)
    {s : Set β} (hs : MeasurableSet s) : (κ ∘ₘ μ).real s = ∫ x, (κ x s).toReal ∂μ := by
  rw [measureReal_def, Measure.bind_apply hs κ.aemeasurable,
    integral_toReal (κ.measurable_coe hs).aemeasurable (ae_of_all _ fun x ↦ measure_lt_top _ _)]

/-- For a Markov kernel `ψ : Kernel α Bool` and measures `P`, `Q`, the sum
`(ψ ∘ₘ P).real {true} + (ψ ∘ₘ Q).real {false}` is
`∫ (ψ x {true}).toReal dP + ∫ (1 - (ψ x {true}).toReal) dQ`. -/
theorem measureReal_comp_true_add_measureReal_comp_false {ψ : Kernel α Bool} [IsMarkovKernel ψ]
    {P Q : Measure α} :
    (ψ ∘ₘ P).real {true} + (ψ ∘ₘ Q).real {false} =
      ∫ x, (ψ x {true}).toReal ∂P + ∫ x, (1 - (ψ x {true}).toReal) ∂Q := by
  rw [ψ.measureReal_comp_eq_integral P (measurableSet_singleton true),
    ψ.measureReal_comp_eq_integral Q (measurableSet_singleton false)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  -- `{true}ᶜ = {false}`, so `ψ x {false} = 1 - ψ x {true}`.
  have h := measureReal_compl (μ := ψ x) (measurableSet_singleton true)
  rw [Bool.compl_singleton, Bool.not_true, probReal_univ] at h
  simpa [measureReal_def] using h

end ProbabilityTheory.Kernel
