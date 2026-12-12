/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.Gamma

import TauCeti.Topology.Algebra.Group.Units

/-!
# Haar measures on `(Φ → ℂ)ˣ` and on `(ℂˣ)^Φ`

For a finite type `Φ`, the units of `Φ → ℂ` and the family `Φ → ℂˣ` are isomorphic topological
groups (`ContinuousMulEquiv.piUnits`). The product `Measure.pi (fun _ ↦ complexUnitsMultHaar)` of
the multiplicative Haar measures of the factors, carried to `(Φ → ℂ)ˣ`, is a Haar measure
`TauCeti.unitsPiMultHaar Φ` there. Integrals against it are integrals over `(ℂˣ)^Φ`, so the gamma
integral computed in `TauCeti.complexUnitsGammaIntegral_eq_prod` transfers to `(Φ → ℂ)ˣ`. Since
every Haar measure is a positive multiple of it, the same holds for `Measure.haar` up to the
factor `Measure.haarScalarFactor Measure.haar (unitsPiMultHaar Φ)`, which is positive.

## Main definitions

* `TauCeti.unitsPiMultHaar Φ`: the product of the Haar measures of the factors, carried to
  `(Φ → ℂ)ˣ`. It is a Haar measure (`TauCeti.isHaarMeasure_unitsPiMultHaar`).

## Main results

* `TauCeti.integral_unitsPiMultHaar`: `∫ f ∂unitsPiMultHaar Φ = ∫ f ∘ piUnits.symm` over
  `(ℂˣ)^Φ`.
* `TauCeti.integrable_unitsPiMultHaar_iff`: the same for integrability.
* `TauCeti.integrable_unitsPiMultHaar_gamma`: the gamma integrand on `(Φ → ℂ)ˣ` is integrable when
  `0 < m_τ + x` for every `τ`.
* `TauCeti.integral_unitsPiMultHaar_gamma`: the gamma integral over `(Φ → ℂ)ˣ` against
  `unitsPiMultHaar Φ` is `complexUnitsGammaIntegral`.
* `TauCeti.integral_isHaarMeasure_units_pi_gamma`: the same integral against any Haar measure `μ`
  is `haarScalarFactor μ (unitsPiMultHaar Φ) * complexUnitsGammaIntegral`.

## Provenance

The integral over `(Φ → ℂ)ˣ` against a Haar measure is the form of `New.Exchange.gammaIntegral` in
`src/Lib/SiegelWeil/Tower/FunctionalEquation.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated there for `Φ` the infinite places of a CM field. The comparison with the product measure on
`(ℂˣ)^Φ` is new.
-/

public section

open MeasureTheory Real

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

/-- **Change of variables to `(ℂˣ)^Φ`.** Integrals against `unitsPiMultHaar Φ` are integrals of
`f ∘ piUnits.symm` against the product of the multiplicative Haar measures of the factors. -/
theorem integral_unitsPiMultHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Φ → ℂ)ˣ → E) :
    ∫ a, f a ∂unitsPiMultHaar Φ =
      ∫ b, f ((ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm b)
        ∂Measure.pi fun _ : Φ ↦ complexUnitsMultHaar :=
  integral_map_equiv
    (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm.toHomeomorph.toMeasurableEquiv f

/-- **Integrability under the change of variables to `(ℂˣ)^Φ`.** `f` is integrable against
`unitsPiMultHaar Φ` if and only if `f ∘ piUnits.symm` is integrable against the product of the
multiplicative Haar measures of the factors. -/
theorem integrable_unitsPiMultHaar_iff {E : Type*} [NormedAddCommGroup E] {f : (Φ → ℂ)ˣ → E} :
    Integrable f (unitsPiMultHaar Φ) ↔
      Integrable (f ∘ (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm)
        (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) :=
  integrable_map_equiv
    (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).symm.toHomeomorph.toMeasurableEquiv f

/-- The gamma integrand on `(Φ → ℂ)ˣ` is integrable against `unitsPiMultHaar Φ` when
`0 < m_τ + x` for every `τ`. -/
theorem integrable_unitsPiMultHaar_gamma (m : Φ → ℕ) {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    Integrable (fun a : (Φ → ℂ)ˣ ↦ rexp (-∑ τ, ‖a.val τ‖ ^ 2) *
      (∏ τ, (‖a.val τ‖ ^ 2) ^ m τ) * (∏ τ, ‖a.val τ‖ ^ 2) ^ x) (unitsPiMultHaar Φ) := by
  rw [integrable_unitsPiMultHaar_iff]
  refine (integrable_complexUnitsGammaWeight_mul_rpow hx).congr
    (Filter.Eventually.of_forall fun b ↦ ?_)
  simp only [Function.comp_apply, ContinuousMulEquiv.val_piUnits_symm_apply,
    complexUnitsGammaWeight_def]

/-- **The gamma integral on `(Φ → ℂ)ˣ`.** For every weight `m` and every real `x`, the integral
over `(Φ → ℂ)ˣ` against `unitsPiMultHaar Φ` of the gamma weight times `(∏_τ |a_τ|²) ^ x` is
`complexUnitsGammaIntegral m x`. -/
theorem integral_unitsPiMultHaar_gamma (m : Φ → ℕ) (x : ℝ) :
    ∫ a : (Φ → ℂ)ˣ, rexp (-∑ τ, ‖a.val τ‖ ^ 2) * (∏ τ, (‖a.val τ‖ ^ 2) ^ m τ) *
      (∏ τ, ‖a.val τ‖ ^ 2) ^ x ∂unitsPiMultHaar Φ = complexUnitsGammaIntegral m x := by
  rw [integral_unitsPiMultHaar, complexUnitsGammaIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  simp only [ContinuousMulEquiv.val_piUnits_symm_apply, complexUnitsGammaWeight_def]

/-- **The gamma integral on `(Φ → ℂ)ˣ` against any Haar measure `μ`.** It is
`complexUnitsGammaIntegral m x` times the positive factor
`Measure.haarScalarFactor μ (unitsPiMultHaar Φ)`, which depends only on `μ`. -/
theorem integral_isHaarMeasure_units_pi_gamma (μ : Measure (Φ → ℂ)ˣ) [μ.IsHaarMeasure]
    (m : Φ → ℕ) (x : ℝ) :
    ∫ a : (Φ → ℂ)ˣ, rexp (-∑ τ, ‖a.val τ‖ ^ 2) * (∏ τ, (‖a.val τ‖ ^ 2) ^ m τ) *
      (∏ τ, ‖a.val τ‖ ^ 2) ^ x ∂μ =
        Measure.haarScalarFactor μ (unitsPiMultHaar Φ) * complexUnitsGammaIntegral m x := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ (unitsPiMultHaar Φ)]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, integral_unitsPiMultHaar_gamma, smul_eq_mul]

end TauCeti
