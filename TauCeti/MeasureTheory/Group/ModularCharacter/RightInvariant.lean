/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# The inversion formula for a right invariant measure

Let `ν` be a right invariant measure, finite on compact sets, on a second countable locally compact
group `H`, with modular character `Δ` (Mathlib's `MeasureTheory.Measure.modularCharacter`).
`TauCeti/MeasureTheory/Group/ModularCharacter.lean` has the formula for left translation of `ν`
(`MeasureTheory.Measure.map_left_mul_eq_modularCharacter_inv_smul`) and the inversion formula for
left Haar measures. This file adds the inversion formula for `ν`,
`∫ Δ(h⁻¹) f(h⁻¹) dν(h) = ∫ f dν`.

## Main results

* `MeasureTheory.Measure.lintegral_modularCharacter_inv_mul_inv`: the inversion formula.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure

open scoped ENNReal

namespace MeasureTheory

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
  [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν]

/-- **The inversion formula for a right invariant measure**:
`∫ Δ(h⁻¹) f(h⁻¹) dν(h) = ∫ f dν`, for every integrand. -/
theorem Measure.lintegral_modularCharacter_inv_mul_inv (f : H → ℝ≥0∞) :
    ∫⁻ h, modularCharacter h⁻¹ * f h⁻¹ ∂ν = ∫⁻ h, f h ∂ν := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  have : NeZero ν.inv := ⟨(Measure.map_ne_zero_iff measurable_inv.aemeasurable).2 hν⟩
  have : ν.inv.IsHaarMeasure := {}
  have h_inv (g : H → ℝ≥0∞) : ∫⁻ h, g h ∂ν.inv = ∫⁻ h, g h⁻¹ ∂ν :=
    lintegral_map_equiv g (MeasurableEquiv.inv H)
  have h := TauCeti.lintegral_inv_eq_lintegral_modularCharacter_mul_of_regular (μ := ν.inv) f
  simpa only [h_inv, inv_inv] using h.symm

end MeasureTheory
