/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.BoundedVariation.VariationMeasure
public import TauCeti.Analysis.Distribution.Mass.TotalVariation
public import TauCeti.Analysis.Distribution.Rectifiable.TopDegree.Basic

/-!
# Boundary mass of scalar-weight currents

For locally integrable weights on the ambient open set, the boundary of the weighted
top-degree current pairs test vector fields with their divergence against the weight.
Its mass is the total variation of the weight, and its local mass on an open subdomain
is the total variation there. The boundary has locally finite mass exactly when the weight has
finite total variation near every compact subset, and its mass measure is then the variation
measure of the weight.

The comparison is adapted from Riccardo Brasca's ColdingMinicozziTheory formalization
in `ForTauCeti/Analysis/Distribution/Rectifiable/TopDegree.lean` at commit `8e1333be`.
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/8e1333be
-/

public noncomputable section

open ContinuousAlternatingMap ContinuousLinearMap Distribution MeasureTheory Module Set
  TestFunction TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {n : ℕ∞} {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  (o : Orientation ℝ E (Fin (k + 1)))

/-- For a weight locally integrable on the ambient open set, the weighted boundary evaluates
on a contracted test field by its divergence pairing with the weight. -/
theorem weightedIntegrationCurrent_comp_extDerivCLM_apply_curryLeft
    {u : E → ℝ} (hu : LocallyIntegrableOn u Ω volume) (φ : 𝓓(Ω, E)) :
    (o.weightedIntegrationCurrent u ∘L extDerivCLM) (postcompCLM o.volumeFormL.curryLeft φ) =
      ∫ x, divergenceCLM φ x * u x ∂volume := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  rw [ContinuousLinearMap.comp_apply, o.weightedIntegrationCurrent_apply hu b hb,
    extDerivCLM_postcompCLM_curryLeft_eq_divergence (Fact.out : finrank ℝ E = k + 1).le]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [postcompCLM_apply, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul]
  rw [o.volumeFormL_apply_orthonormal b hb, mul_one, mul_comm]

/-- For a weight locally integrable on the ambient open set, the boundary mass of the weighted
current is the total variation of the weight there. -/
@[simp]
theorem mass_weightedIntegrationCurrent_comp_extDerivCLM_eq_totalVariationOn {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    mass (o.weightedIntegrationCurrent u ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) =
      TauCeti.totalVariationOn volume Ω u :=
  o.mass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul _
    (o.weightedIntegrationCurrent_comp_extDerivCLM_apply_curryLeft hu)

/-- For a weight locally integrable on the ambient open set, the local boundary mass on an
open subdomain is the total variation of the weight there. -/
@[simp]
theorem localMass_weightedIntegrationCurrent_comp_extDerivCLM_eq_totalVariationOn {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) {W : Opens E} (hW : W ≤ Ω) :
    localMass (o.weightedIntegrationCurrent u ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) W =
      TauCeti.totalVariationOn volume W u := by
  rw [← mass_comp_monoCLM hW, ← ContinuousLinearMap.coe_comp,
    ← ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM,
    o.weightedIntegrationCurrent_comp_monoCLM hu hW]
  exact o.mass_weightedIntegrationCurrent_comp_extDerivCLM_eq_totalVariationOn (hu.mono_set hW)

/-- For a weight locally integrable on the ambient open set, the boundary of the weighted current
has locally finite mass exactly when the weight has finite total variation near every compact
subset of the ambient open set. -/
theorem hasLocallyFiniteMass_weightedIntegrationCurrent_comp_extDerivCLM_iff {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    HasLocallyFiniteMass (o.weightedIntegrationCurrent u ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) ↔
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.totalVariationOn volume U u ≠ ∞ := by
  constructor
  · intro hT K hK hKΩ
    obtain ⟨U, hKU, hUfin⟩ := hT.exists_open_localMass_ne_top hK hKΩ
    refine ⟨Ω ⊓ U, subset_inter hKΩ hKU, ?_⟩
    rw [← o.localMass_weightedIntegrationCurrent_comp_extDerivCLM_eq_totalVariationOn hu
      inf_le_left]
    exact ne_top_of_le_ne_top hUfin (localMass_mono inf_le_right)
  · refine fun hfin ↦ (hasLocallyFiniteMass_iff_localMass_ne_top _).2 fun K hK hKΩ ↦ ?_
    obtain ⟨U, hKU, hUfin⟩ := hfin K hK hKΩ
    refine ne_top_of_le_ne_top hUfin ((localMass_mono (subset_inter hKΩ hKU)).trans ?_)
    exact (o.localMass_weightedIntegrationCurrent_comp_extDerivCLM_eq_totalVariationOn hu
      inf_le_left).trans_le (TauCeti.totalVariationOn_mono inf_le_right)

/-- For a weight locally integrable on the ambient open set, the mass measure of the boundary
of the weighted current is the variation measure of the weight. Both are measures on `Ω` and
are zero by convention when the weight fails to have locally finite variation in `Ω`. -/
@[simp]
theorem massMeasure_weightedIntegrationCurrent_comp_extDerivCLM_eq_variationMeasure {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    massMeasure (o.weightedIntegrationCurrent u ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) =
      TauCeti.variationMeasure volume Ω u := by
  have hfin := o.hasLocallyFiniteMass_weightedIntegrationCurrent_comp_extDerivCLM_iff (Ω := Ω) hu
  by_cases hT : HasLocallyFiniteMass (o.weightedIntegrationCurrent u ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _))
  · refine Measure.OuterRegular.ext_isOpen fun U hU ↦ ?_
    let W : Opens E := ⟨Subtype.val '' U, Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U hU⟩
    have hW : W ≤ Ω := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hUW : ((↑) : Ω → E) ⁻¹' (W : Set E) = U :=
      preimage_image_eq _ Subtype.val_injective
    rw [← hUW, massMeasure_preimage_coe hT W.isOpen,
      o.localMass_weightedIntegrationCurrent_comp_extDerivCLM_eq_totalVariationOn hu hW,
      TauCeti.variationMeasure_preimage_coe hu (hfin.mp hT) hW]
  · rw [massMeasure_of_not_hasLocallyFiniteMass hT,
      TauCeti.variationMeasure_eq_zero_of_not (fun h ↦ hT (hfin.mpr h.2))]

end Orientation
