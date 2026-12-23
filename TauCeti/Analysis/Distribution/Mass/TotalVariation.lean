/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.VariationMeasure
public import TauCeti.Analysis.Distribution.Mass.Measure
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm

import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Mass and total variation from a divergence pairing

For a current that pairs oriented volume-form contractions with the integral of the
divergence against a scalar weight, its mass is the test-field supremum defining
`TauCeti.totalVariationOn`. For a locally integrable weight on the ambient open set,
this supremum measures the variation of its distributional derivative.
-/

public noncomputable section

open ContinuousAlternatingMap Distribution MeasureTheory Module Set TestFunction TopologicalSpace
open scoped Distributions ENNReal

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  (o : Orientation ℝ E (Fin (k + 1))) {Ω : Opens E}
  {𝓕 : Type*} [FunLike 𝓕 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) ℝ]
  [LinearMapClass 𝓕 ℝ 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) ℝ]

/-- The mass of a current whose contraction by the oriented volume form gives the divergence
pairing with a scalar weight equals the supremum defining `totalVariationOn`. For a weight locally
integrable on the ambient open set, this is its distributional variation there. -/
theorem mass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul
    (T : 𝓕) {μ : Measure E} {u : E → ℝ}
    (hT : ∀ φ : 𝓓(Ω, E), T (postcompCLM o.volumeFormL.curryLeft φ) =
      ∫ x, divergenceCLM φ x * u x ∂μ) :
    mass T = TauCeti.totalVariationOn μ Ω u := by
  let e := o.volumeFormContractionLinearIsometryEquiv
  have hC : (postcompCLM e.toContinuousLinearEquiv.toContinuousLinearMap :
      𝓓(Ω, E) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) = postcompCLM o.volumeFormL.curryLeft := by
    ext φ x v
    simp [e]
  rw [← mass_comp_postcompCLM_linearIsometryEquiv T e, hC]
  let S := (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ).comp
    (postcompCLM o.volumeFormL.curryLeft : 𝓓(Ω, E) →L[ℝ] _).toLinearMap
  have hS : ⇑S = ⇑T ∘ ⇑(postcompCLM o.volumeFormL.curryLeft) := by
    simp only [S, LinearMap.coe_comp, LinearMap.coe_ofClass, ContinuousLinearMap.coe_coe]
  rw [← hS, ← localMass_univ, localMass_eq_iSup_ofReal_apply, TauCeti.totalVariationOn_def]
  simp only [subset_univ, iSup_pos]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  simpa only [S, LinearMap.comp_apply, LinearMap.coe_ofClass, ContinuousLinearMap.coe_coe]
    using hT φ

variable (T : 𝓕) {μ : Measure E} {u : E → ℝ}
  (hT : ∀ φ : 𝓓(Ω, E), T (postcompCLM o.volumeFormL.curryLeft φ) =
    ∫ x, divergenceCLM φ x * u x ∂μ)

include hT

/-- On an open subdomain, the local mass of a divergence pairing is the total variation
of its scalar weight on that subdomain. -/
theorem localMass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul
    {W : Opens E} (hW : W ≤ Ω) : localMass T W = TauCeti.totalVariationOn μ W u := by
  let ι : 𝓓(W, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) := monoCLM ℝ
  let S := (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ).comp ι.toLinearMap
  have hS : ⇑S = ⇑T ∘ ⇑ι := by
    simp only [S, LinearMap.coe_comp, LinearMap.coe_ofClass, ContinuousLinearMap.coe_coe]
  rw [← mass_comp_monoCLM (f := T) hW, ← hS]
  apply o.mass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul
  intro φ
  simp only [S, ι, LinearMap.comp_apply, LinearMap.coe_ofClass, ContinuousLinearMap.coe_coe]
  rw [← postcompCLM_monoCLM, hT]
  simp only [divergenceCLM_monoCLM hW φ]

/-- A divergence pairing has locally finite mass exactly when its weight has finite total
variation on an open neighborhood of every compact subset of the ambient domain. -/
theorem hasLocallyFiniteMass_iff_of_apply_curryLeft_eq_integral_divergenceCLM_mul :
    HasLocallyFiniteMass T ↔
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.totalVariationOn μ U u ≠ ∞ := by
  constructor
  · intro hfin K hK hKΩ
    obtain ⟨U, hKU, hUfin⟩ := hfin.exists_open_localMass_ne_top hK hKΩ
    refine ⟨Ω ⊓ U, subset_inter hKΩ hKU, ?_⟩
    rw [← o.localMass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul
      T hT inf_le_left]
    exact ne_top_of_le_ne_top hUfin (localMass_mono inf_le_right)
  · refine fun hfin ↦ (hasLocallyFiniteMass_iff_localMass_ne_top _).2 fun K hK hKΩ ↦ ?_
    obtain ⟨U, hKU, hUfin⟩ := hfin K hK hKΩ
    refine ne_top_of_le_ne_top hUfin ((localMass_mono (subset_inter hKΩ hKU)).trans ?_)
    exact (o.localMass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul
      T hT inf_le_left).trans_le (TauCeti.totalVariationOn_mono inf_le_right)

/-- The mass measure of a divergence pairing with a locally integrable weight is the
variation measure of the weight. -/
theorem massMeasure_eq_variationMeasure_of_apply_curryLeft_eq_integral_divergenceCLM_mul
    [BorelSpace E] (hu : LocallyIntegrableOn u Ω μ) :
    massMeasure T = TauCeti.variationMeasure μ Ω u := by
  have hfin := o.hasLocallyFiniteMass_iff_of_apply_curryLeft_eq_integral_divergenceCLM_mul T hT
  by_cases h : HasLocallyFiniteMass T
  · refine TauCeti.eq_variationMeasure hu (hfin.mp h) fun W hW ↦ ?_
    rw [massMeasure_preimage_coe h W.isOpen,
      o.localMass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul T hT hW]
  · rw [massMeasure_of_not_hasLocallyFiniteMass h,
      TauCeti.variationMeasure_eq_zero_of_not (fun h' ↦ h (hfin.mpr h'.2))]

end Orientation
