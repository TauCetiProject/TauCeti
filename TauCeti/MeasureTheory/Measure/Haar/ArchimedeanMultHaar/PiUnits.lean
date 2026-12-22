/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Arithmetic
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar

/-!
# Haar measures on `(Φ → ℂ)ˣ` and on `(ℂˣ)^Φ`

For a finite type `Φ`, the units of `Φ → ℂ` and the family `Φ → ℂˣ` are isomorphic topological
groups (`ContinuousMulEquiv.piUnits`). The product `Measure.pi (fun _ ↦ complexUnitsMultHaar)` of
the multiplicative Haar measures of the factors, carried to `(Φ → ℂ)ˣ`, is a Haar measure
`TauCeti.unitsPiMultHaar Φ` there, and `ContinuousMulEquiv.piUnits` is measure preserving from it to
the product measure. Every left-invariant measure on `(Φ → ℂ)ˣ` that is finite on compacts is the
multiple `Measure.haarScalarFactor μ (unitsPiMultHaar Φ) • unitsPiMultHaar Φ`
(Mathlib's `Measure.isMulLeftInvariant_eq_smul`).

## Main definitions

* `TauCeti.unitsPiMultHaar Φ`: the product of the Haar measures of the factors, carried to
  `(Φ → ℂ)ˣ`. It is a Haar measure (`TauCeti.isHaarMeasure_unitsPiMultHaar`).

## Main results

* `TauCeti.measurePreserving_piUnits`: the measurable equivalence `MeasurableEquiv.piUnits`
  (from `TauCeti.MeasureTheory.Group.Arithmetic`) is measure preserving from
  `unitsPiMultHaar Φ` to the product measure, so integrals, integrability and almost-everywhere
  statements transfer along it with Mathlib's `MeasurePreserving` API.

The gamma integral over `(Φ → ℂ)ˣ` is computed from this in
`TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.Gamma`.
-/

public section

open MeasureTheory

namespace TauCeti

variable (Φ : Type*) [Fintype Φ]

/-- The product of the multiplicative Haar measures of the factors of `(ℂˣ)^Φ`, carried to the
units of `Φ → ℂ` along `ContinuousMulEquiv.piUnits`. -/
noncomputable def unitsPiMultHaar : Measure (Φ → ℂ)ˣ :=
  (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar).map
    (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm

theorem unitsPiMultHaar_def : unitsPiMultHaar Φ = (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar).map
    (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm :=
  (rfl)

instance isHaarMeasure_unitsPiMultHaar : (unitsPiMultHaar Φ).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map _ _

/-- The measurable equivalence `MeasurableEquiv.piUnits : (Φ → ℂ)ˣ ≃ᵐ (Φ → ℂˣ)` carries
`unitsPiMultHaar Φ` to the product of the multiplicative Haar measures of the factors. Integrals
and integrability transfer along it with Mathlib's `MeasurePreserving.integral_comp'` and
`MeasurePreserving.integrable_comp_of_integrable`. -/
theorem measurePreserving_piUnits :
    MeasurePreserving (MeasurableEquiv.piUnits (M := fun _ : Φ ↦ ℂ)) (unitsPiMultHaar Φ)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) := by
  have h := (MeasurableEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm.measurePreserving_symm
    (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar)
  rw [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_piUnits_symm] at h
  have e : ⇑(ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm = MulEquiv.piUnits.symm :=
    funext fun y ↦ Units.ext <| funext fun i ↦ by
      rw [ContinuousMulEquiv.val_piUnits_symm_apply, MulEquiv.val_piUnits_symm_apply]
  rw [unitsPiMultHaar_def, e]
  exact h

end TauCeti
