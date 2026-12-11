/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.VariationMeasure
public import TauCeti.Analysis.Distribution.Rectifiable.Restriction
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Distribution.TestFunction.IntegrationCurrent
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Perimeter as the boundary mass of the integration current

This file identifies the mass of a current given by the divergence pairing with a scalar weight
with the weight's total variation in an oriented Euclidean space. In particular, the boundary
mass of the integration current restricted to a measurable set is its De Giorgi perimeter.
It uses the volume-form
contraction isometry from `TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm`
and the exterior-derivative/divergence identity from
`TauCeti.Analysis.Distribution.TestFunction.ExtDeriv` to compare the test forms defining
boundary mass with the test vector fields defining perimeter.

## Main results

* `Orientation.mass_eq_totalVariationOn_of_apply_curryLeft`:
  the mass of a current whose volume-form contraction is the divergence pairing with a scalar
  weight equals that weight's total variation on the ambient open set.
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
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  (o : Orientation ℝ E (Fin (k + 1)))

variable [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : Set E}

omit [Fact (finrank ℝ E = k + 1)] in
/-- The restriction to a measurable set of the standard top-dimensional integration current
evaluates a test form by integrating its oriented coefficient over that set. -/
theorem massRestrict_integrationCurrent_apply {n : ℕ∞} (hA : MeasurableSet A)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ E) (hb : b.toBasis.orientation = o)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ)) :
    massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ω =
      ∫ x in A, ω x b ∂volume := by
  have hdim : finrank ℝ E = k + 1 := by simpa using finrank_eq_card_basis b.toBasis
  have hμ : (μHE[k + 1] : Measure E) = volume := by
    rw [← hdim]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have h₁ : LocallyIntegrableOn (1 : E → ℝ) Ω μHE[k + 1] := by
    rw [hμ]
    exact (locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _
  have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω μHE[k + 1] :=
    LocallyIntegrableOn.indicator_of_closure (s := (Ω : Set E)) (t := A)
      (h₁.mono_set inter_subset_left) hA.nullMeasurableSet
  have hframe : (frameCurrent (1 : E → ℝ) (fun _ ↦ b) :
      𝓓^{n}(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ) = o.integrationCurrent Ω := by
    ext ζ
    rw [frameCurrent_apply h₁ measurable_const (fun _ _ ↦ b.orthonormal),
      o.integrationCurrent_apply_eq_integral_volume b hb, hμ]
    simp
  rw [← hframe, massRestrict_frameCurrent h₁ measurable_const (fun _ _ ↦ b.orthonormal) hA,
    frameCurrent_indicator_one_apply hA hAi measurable_const (fun _ _ ↦ b.orthonormal), hμ]

/-- Restricting the set current to tests on a smaller open set gives the set current on
that open set. -/
@[simp]
theorem massRestrict_integrationCurrent_comp_monoCLM {n : ℕ∞} (hA : MeasurableSet A)
    {Ω' : Opens E} (h : Ω' ≤ Ω) :
    massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (monoCLM ℝ : 𝓓^{n}(Ω', E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ]
        𝓓^{n}(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ)) =
      massRestrict (o.integrationCurrent Ω') (hA.preimage measurable_subtypeVal) := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  ext ω
  simp [o.massRestrict_integrationCurrent_apply hA b hb, monoCLM_apply, h]

/-- The boundary of the set current evaluated on a contracted test vector field is the integral
of the divergence over the set. -/
theorem massRestrict_integrationCurrent_comp_extDerivCLM_apply_curryLeft (hA : MeasurableSet A)
    (φ : 𝓓(Ω, E)) :
    (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      extDerivCLM) (postcompCLM o.volumeFormL.curryLeft φ) =
      ∫ x in A, divergenceCLM φ x ∂volume := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  simp [extDerivCLM_postcompCLM_curryLeft_eq_divergence
    (Fact.out : finrank ℝ E = k + 1).le, o.massRestrict_integrationCurrent_apply hA b hb,
    o.volumeFormL_apply_orthonormal b hb]

/-- The mass of a codimension-one current is the variation of a weight
when its contraction by the oriented volume form is the divergence pairing with that weight. -/
theorem mass_eq_totalVariationOn_of_apply_curryLeft
    (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) {u : E → ℝ}
    (hT : ∀ φ : 𝓓(Ω, E), T (postcompCLM o.volumeFormL.curryLeft φ) =
      ∫ x, divergenceCLM φ x * u x ∂volume) :
    mass T = TauCeti.totalVariationOn volume Ω u := by
  let e := o.volumeFormContractionLinearIsometryEquiv
  let C : 𝓓(Ω, E) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) :=
    postcompCLM e.toContinuousLinearEquiv.toContinuousLinearMap
  have hC : C = postcompCLM o.volumeFormL.curryLeft := by
    ext φ x v
    simp [C, e]
  rw [← mass_comp_postcompCLM_linearIsometryEquiv T e]
  -- The isometry's linear map is definitionally the map used in the abbreviation C.
  change mass (T ∘L C) = _
  rw [hC]
  rw [← localMass_univ, localMass_eq_iSup_ofReal_apply, TauCeti.totalVariationOn_def]
  simp only [subset_univ, iSup_pos]
  exact iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal (hT φ)

/-- The mass of the boundary of the top-dimensional integration current restricted to `A` is
the perimeter of `A` relative to the open set `Ω`. Either side may be infinite. -/
@[simp]
theorem mass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter (hA : MeasurableSet A) :
    mass (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) = TauCeti.perimeter volume Ω A := by
  rw [TauCeti.perimeter_def]
  apply o.mass_eq_totalVariationOn_of_apply_curryLeft
  intro φ
  rw [o.massRestrict_integrationCurrent_comp_extDerivCLM_apply_curryLeft hA,
    ← integral_indicator hA]
  congr 1
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

/-- Restricting the tests to an open subset gives the perimeter of the same set in that
open subset. -/
@[simp]
theorem localMass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter
    (hA : MeasurableSet A)
    {Ω' : Opens E} (h : Ω' ≤ Ω) :
    localMass (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) Ω' =
      TauCeti.perimeter volume Ω' A := by
  let T := massRestrict (o.integrationCurrent (n := ⊤) Ω) (hA.preimage measurable_subtypeVal)
  let D : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _ := extDerivCLM
  -- Fold the named current and exterior-derivative map.
  change localMass (T ∘L D) Ω' = _
  rw [← mass_comp_monoCLM h, ← ContinuousLinearMap.coe_comp]
  -- Fold the exterior-derivative map D after restricting the tests.
  change mass ((T ∘L D) ∘L monoCLM ℝ) = _
  rw [← ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM,
    o.massRestrict_integrationCurrent_comp_monoCLM hA h]
  exact o.mass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter hA

/-- The set current has locally finite boundary mass exactly when the set has locally
finite perimeter in the ambient open set. -/
theorem hasLocallyFiniteMass_massRestrict_integrationCurrent_comp_extDerivCLM_iff
    (hA : MeasurableSet A) :
    HasLocallyFiniteMass (massRestrict (o.integrationCurrent Ω)
      (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) ↔
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.perimeter volume U A ≠ ∞ := by
  let T := massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
    (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)
  constructor
  · intro hT K hK hKΩ
    obtain ⟨U, hKU, hUfin⟩ := hT.exists_open_localMass_ne_top hK hKΩ
    refine ⟨Ω ⊓ U, subset_inter hKΩ hKU, ?_⟩
    rw [← o.localMass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter hA inf_le_left]
    exact ne_top_of_le_ne_top hUfin (localMass_mono inf_le_right)
  · refine fun hfin ↦ (hasLocallyFiniteMass_iff_localMass_ne_top T).2 fun K hK hKΩ ↦ ?_
    obtain ⟨U, hKU, hUfin⟩ := hfin K hK hKΩ
    have hle : localMass T (↑(Ω ⊓ U) : Set E) ≤ TauCeti.perimeter volume U A := by
      exact (o.localMass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter
        hA inf_le_left).trans_le (TauCeti.perimeter_mono inf_le_right)
    exact ne_top_of_le_ne_top hUfin
      ((localMass_mono (f := T) (subset_inter hKΩ hKU)).trans hle)

/-- The boundary current's mass measure is the variation measure of the indicator. Both are
measures on `Ω` and are zero by convention when `A` fails to have locally finite perimeter
in `Ω`. -/
@[simp]
theorem massMeasure_massRestrict_integrationCurrent_comp_extDerivCLM_eq_variationMeasure
    (hA : MeasurableSet A) :
    massMeasure (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) =
      TauCeti.variationMeasure volume Ω (A.indicator 1) := by
  let T := massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
    (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)
  have hfin : HasLocallyFiniteMass T ↔
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.totalVariationOn volume U (A.indicator 1) ≠ ∞ := by
    simpa only [TauCeti.perimeter_def] using
      o.hasLocallyFiniteMass_massRestrict_integrationCurrent_comp_extDerivCLM_iff hA
  -- Fold the named boundary current before splitting on local finiteness.
  change massMeasure T = _
  by_cases hT : HasLocallyFiniteMass T
  · have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω volume :=
      locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)
    apply Measure.OuterRegular.ext_isOpen
    intro U hU
    let W : Opens E := ⟨Subtype.val '' U, Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U hU⟩
    have hW : W ≤ Ω := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hUW : ((↑) : Ω → E) ⁻¹' (W : Set E) = U :=
      preimage_image_eq _ Subtype.val_injective
    rw [← hUW, massMeasure_preimage_coe hT W.isOpen,
      o.localMass_massRestrict_integrationCurrent_comp_extDerivCLM_eq_perimeter hA hW,
      TauCeti.variationMeasure_preimage_coe hAi (hfin.mp hT) hW, TauCeti.perimeter_def]
  · rw [massMeasure_of_not_hasLocallyFiniteMass hT,
      TauCeti.variationMeasure_eq_zero_of_not (fun h ↦ hT (hfin.mpr h.2))]

end Orientation
