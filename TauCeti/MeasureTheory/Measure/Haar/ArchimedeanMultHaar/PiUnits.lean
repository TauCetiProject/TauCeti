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
`TauCeti.unitsPiMultHaar Φ` there. Integrals and integrability against it are those of the
corresponding functions on `(ℂˣ)^Φ`. Every left-invariant measure on `(Φ → ℂ)ˣ` that is finite on
compacts is the multiple `Measure.haarScalarFactor μ (unitsPiMultHaar Φ) • unitsPiMultHaar Φ`
(Mathlib's `Measure.isMulLeftInvariant_eq_smul`).

## Main definitions

* `TauCeti.unitsPiMultHaar Φ`: the product of the Haar measures of the factors, carried to
  `(Φ → ℂ)ˣ`. It is a Haar measure (`TauCeti.isHaarMeasure_unitsPiMultHaar`).

## Main results

* `TauCeti.measurePreserving_piUnits`: `piUnits` is measure preserving from `unitsPiMultHaar Φ` to
  the product measure.
* `TauCeti.integral_unitsPiMultHaar`: `∫ f ∂unitsPiMultHaar Φ = ∫ f ∘ piUnits.symm` over
  `(ℂˣ)^Φ`.
* `TauCeti.integrable_unitsPiMultHaar_iff`: the same for integrability.

The gamma integral over `(Φ → ℂ)ˣ` is computed from these in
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

omit [Fintype Φ] in
/-- `piUnits.symm : (ℂˣ)^Φ → (Φ → ℂ)ˣ` is a measurable embedding. -/
private theorem measurableEmbedding_piUnits_symm [Finite Φ] :
    MeasurableEmbedding (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm := by
  simpa only [Homeomorph.coe_ofClass] using
    (Homeomorph.ofClass (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm).measurableEmbedding

/-- `ContinuousMulEquiv.piUnits` carries `unitsPiMultHaar Φ` to the product of the multiplicative
Haar measures of the factors. -/
theorem measurePreserving_piUnits :
    MeasurePreserving (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)) (unitsPiMultHaar Φ)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) := by
  have hm : Measurable (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)) := by
    simpa only [Homeomorph.coe_ofClass] using
      (Homeomorph.ofClass (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ))).measurable
  refine ⟨hm, ?_⟩
  rw [unitsPiMultHaar_def, Measure.map_map hm (measurableEmbedding_piUnits_symm Φ).measurable]
  simp only [Function.comp_def, ContinuousMulEquiv.apply_symm_apply, Measure.map_id']

/-- **Change of variables to `(ℂˣ)^Φ`.** Integrals against `unitsPiMultHaar Φ` are integrals of
`f ∘ piUnits.symm` against the product of the multiplicative Haar measures of the factors. -/
theorem integral_unitsPiMultHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Φ → ℂ)ˣ → E) :
    ∫ a, f a ∂unitsPiMultHaar Φ =
      ∫ b, f ((ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm b)
        ∂Measure.pi fun _ : Φ ↦ complexUnitsMultHaar := by
  rw [unitsPiMultHaar_def]
  exact (measurableEmbedding_piUnits_symm Φ).integral_map f

/-- **Integrability under the change of variables to `(ℂˣ)^Φ`.** `f` is integrable against
`unitsPiMultHaar Φ` if and only if `f ∘ piUnits.symm` is integrable against the product of the
multiplicative Haar measures of the factors. -/
theorem integrable_unitsPiMultHaar_iff {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {f : (Φ → ℂ)ˣ → ε} :
    Integrable f (unitsPiMultHaar Φ) ↔
      Integrable (f ∘ (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm)
        (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) := by
  rw [unitsPiMultHaar_def]
  exact (measurableEmbedding_piUnits_symm Φ).integrable_map_iff

end TauCeti
