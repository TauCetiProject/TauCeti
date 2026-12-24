/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.Distribution.Rectifiable.TopDegree.Comparison
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Perimeter as the boundary mass of the integration current

The boundary mass of the integration current restricted to a measurable set is
its De Giorgi perimeter. Its indicator is locally integrable on the ambient open
set, so the scalar-weight comparison identifies the mass with the test-field
supremum defining the variation of the indicator.

## Main results

* `Orientation.mass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter`:
  the boundary mass of the set current is its perimeter relative to the ambient open set.
* `Orientation.localMass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter`:
  the local boundary mass on an open subset of the ambient open set is the perimeter there.
* `Orientation.hasLocallyFiniteMass_massRestrict_integrationCurrent_comp_extDerivCLM_iff`:
  the set current has locally finite boundary mass exactly when the set has locally finite
  perimeter in the ambient open set.
* `Orientation.massMeasure_massRestrict_integrationCurrent_comp_extDerivCLM_eq_variationMeasure`:
  the boundary mass measure equals the variation measure of the indicator on the ambient
  open set. Both measures are zero by convention when locally finite perimeter fails there.

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.7 and 4.5.6.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, §12.1.
-/

public noncomputable section

open ContinuousAlternatingMap Distribution MeasureTheory Module Set TestFunction TopologicalSpace
open scoped Distributions ENNReal

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : Set E}

section Current

variable {m : ℕ} (o : Orientation ℝ E (Fin m)) {n : ℕ∞}

/-- The restriction to a measurable set of the standard top-dimensional integration current
evaluates a test form by integrating its oriented coefficient over that set. -/
theorem massRestrict_integrationCurrent_apply (hA : MeasurableSet A)
    (b : OrthonormalBasis (Fin m) ℝ E) (hb : b.toBasis.orientation = o)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ω =
      ∫ x in A, ω x b ∂volume := by
  have : Fact (finrank ℝ E = m) := ⟨by simpa using finrank_eq_card_basis b.toBasis⟩
  have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω volume :=
    locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)
  rw [← o.weightedIntegrationCurrent_indicator_one hA,
    o.weightedIntegrationCurrent_apply hAi b hb]
  simpa only [Pi.one_def, smul_eq_mul] using
    TauCeti.integral_indicator_one_smul (𝕜 := ℝ) (μ := volume) (f := fun x ↦ ω x b) hA

/-- Restricting the set current to tests on a smaller open set gives the set current on
that open set. Both currents are zero if the degree is not the dimension of the space. -/
@[simp]
theorem massRestrict_integrationCurrent_comp_monoCLM (hA : MeasurableSet A)
    {Ω' : Opens E} (h : Ω' ≤ Ω) :
    massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (monoCLM ℝ : 𝓓^{n}(Ω', E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) =
      massRestrict (o.integrationCurrent Ω') (hA.preimage measurable_subtypeVal) := by
  by_cases hm : finrank ℝ E = m
  swap
  · rw [o.integrationCurrent_eq_zero_of_finrank_ne Ω hm,
      o.integrationCurrent_eq_zero_of_finrank_ne Ω' hm]
    simp
  have : Fact (finrank ℝ E = m) := ⟨hm⟩
  have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω volume :=
    locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)
  rw [← o.weightedIntegrationCurrent_indicator_one hA,
    o.weightedIntegrationCurrent_comp_monoCLM hAi h,
    o.weightedIntegrationCurrent_indicator_one hA]

end Current

section Boundary

variable {k : ℕ} [Fact (finrank ℝ E = k + 1)] (o : Orientation ℝ E (Fin (k + 1)))

/-- The boundary of the set current evaluated on a contracted test vector field is the integral
of the divergence over the set. -/
theorem massRestrict_integrationCurrent_comp_extDerivCLM_apply_curryLeft (hA : MeasurableSet A)
    (φ : 𝓓(Ω, E)) :
    (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      extDerivCLM) (postcompCLM o.volumeFormL.curryLeft φ) =
      ∫ x in A, divergenceCLM φ x ∂volume := by
  have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω volume :=
    locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)
  rw [← o.weightedIntegrationCurrent_indicator_one hA,
    o.weightedIntegrationCurrent_comp_extDerivCLM_apply_curryLeft hAi]
  simpa only [Pi.one_def, smul_eq_mul, mul_comm] using
    TauCeti.integral_indicator_one_smul (𝕜 := ℝ) (μ := volume) (f := fun x ↦ divergenceCLM φ x) hA

/-- The mass of the boundary of the top-dimensional integration current restricted to `A` is
the perimeter of `A` relative to the open set `Ω`. Either side may be infinite. -/
@[simp]
theorem mass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter (hA : MeasurableSet A) :
    mass (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) = TauCeti.perimeter volume Ω A := by
  rw [← o.weightedIntegrationCurrent_indicator_one hA, TauCeti.perimeter_def]
  exact o.mass_weightedIntegrationCurrent_comp_extDerivCLM_eq_totalVariationOn
    (locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ))

/-- Restricting the tests to an open subset gives the perimeter of the same set in that
open subset. -/
@[simp]
theorem localMass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter
    (hA : MeasurableSet A)
    {Ω' : Opens E} (h : Ω' ≤ Ω) :
    localMass (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) Ω' =
      TauCeti.perimeter volume Ω' A := by
  rw [← o.weightedIntegrationCurrent_indicator_one hA, TauCeti.perimeter_def]
  exact o.localMass_weightedIntegrationCurrent_comp_extDerivCLM_eq_totalVariationOn
    (locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)) h

/-- The set current has locally finite boundary mass exactly when the set has locally
finite perimeter in the ambient open set. -/
theorem hasLocallyFiniteMass_massRestrict_integrationCurrent_comp_extDerivCLM_iff
    (hA : MeasurableSet A) :
    HasLocallyFiniteMass (massRestrict (o.integrationCurrent Ω)
      (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) ↔
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.perimeter volume U A ≠ ∞ := by
  have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω volume :=
    locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)
  rw [← o.weightedIntegrationCurrent_indicator_one hA]
  simpa only [TauCeti.perimeter_def] using
    o.hasLocallyFiniteMass_weightedIntegrationCurrent_comp_extDerivCLM_iff hAi

/-- The boundary current's mass measure is the variation measure of the indicator. Both are
measures on `Ω` and are zero by convention when `A` fails to have locally finite perimeter
in `Ω`. -/
@[simp]
theorem massMeasure_massRestrict_integrationCurrent_comp_extDerivCLM_eq_variationMeasure
    (hA : MeasurableSet A) :
    massMeasure (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) =
      TauCeti.variationMeasure volume Ω (A.indicator 1) := by
  rw [← o.weightedIntegrationCurrent_indicator_one hA]
  exact o.massMeasure_weightedIntegrationCurrent_comp_extDerivCLM_eq_variationMeasure _

end Boundary

end Orientation
