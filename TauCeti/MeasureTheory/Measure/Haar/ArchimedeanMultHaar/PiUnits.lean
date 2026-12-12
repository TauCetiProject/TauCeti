/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

* `TauCeti.measurePreserving_piUnits`: `piUnits` is measure preserving from `unitsPiMultHaar Φ` to
  the product measure, so integrals, integrability and almost-everywhere statements transfer along
  it with Mathlib's `MeasurePreserving` API.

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

/-- `ContinuousMulEquiv.piUnits` carries `unitsPiMultHaar Φ` to the product of the multiplicative
Haar measures of the factors. Integrals and integrability transfer along it with Mathlib's
`MeasurePreserving.integral_comp` and `MeasurePreserving.integrable_comp_emb`. -/
theorem measurePreserving_piUnits :
    MeasurePreserving (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)) (unitsPiMultHaar Φ)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) := by
  rw [unitsPiMultHaar_def]
  set u := ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)
  have hcoe : ⇑u.toHomeomorph = ⇑u := by
    rw [ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass]
  have hsymm : ⇑u.toHomeomorph.symm = ⇑u.symm := by
    funext b
    refine u.toHomeomorph.injective ?_
    rw [Homeomorph.apply_symm_apply, hcoe, ContinuousMulEquiv.apply_symm_apply]
  have h := u.toHomeomorph.toMeasurableEquiv.symm.measurePreserving_symm
    (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar)
  rwa [MeasurableEquiv.symm_symm, Homeomorph.toMeasurableEquiv_coe,
    Homeomorph.toMeasurableEquiv_symm_coe, hsymm, hcoe] at h

end TauCeti
