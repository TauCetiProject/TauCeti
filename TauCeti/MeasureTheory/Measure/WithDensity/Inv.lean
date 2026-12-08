/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Dividing a measure equation by a density

For a density `f` that is almost everywhere neither `0` nor `∞`, weighting by `f` is inverted by
weighting by `f⁻¹` (Mathlib's `MeasureTheory.withDensity_inv_same₀`). Hence an equation
`μ.withDensity f = ν` between measures can be solved for `μ`.

## Main results

* `MeasureTheory.withDensity_eq_iff_eq_withDensity_inv`: `μ.withDensity f = ν` if and only if
  `μ = ν.withDensity f⁻¹`, when `f` is almost everywhere neither `0` nor `∞` for both `μ`
  and `ν`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ≥0∞}

/-- **Dividing a measure equation by a density**: if `f` is almost everywhere neither `0` nor `∞`
with respect to both `μ` and `ν`, then `μ.withDensity f = ν` if and only if
`μ = ν.withDensity f⁻¹`. The hypotheses on `μ` give the forward implication and those on `ν`
the converse. -/
theorem withDensity_eq_iff_eq_withDensity_inv (hμ : AEMeasurable f μ) (hν : AEMeasurable f ν)
    (hμ0 : ∀ᵐ x ∂μ, f x ≠ 0) (hμt : ∀ᵐ x ∂μ, f x ≠ ∞) (hν0 : ∀ᵐ x ∂ν, f x ≠ 0)
    (hνt : ∀ᵐ x ∂ν, f x ≠ ∞) :
    μ.withDensity f = ν ↔ μ = ν.withDensity fun x ↦ (f x)⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, withDensity_inv_same₀ hμ hμ0 hμt]
  · have hinv := withDensity_inv_same₀ hν.fun_inv
      (hνt.mono fun x hx ↦ ENNReal.inv_ne_zero.2 hx) (hν0.mono fun x hx ↦ ENNReal.inv_ne_top.2 hx)
    simpa only [inv_inv, ← h] using hinv

end MeasureTheory
