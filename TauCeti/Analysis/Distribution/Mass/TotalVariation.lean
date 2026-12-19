/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm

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
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  (o : Orientation ℝ E (Fin (k + 1))) {Ω : Opens E}

/-- The mass of a current whose contraction by the oriented volume form gives the divergence
pairing with a scalar weight equals the supremum defining `totalVariationOn`. For a weight locally
integrable on the ambient open set, this is its distributional variation there. -/
theorem mass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul
    (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) {u : E → ℝ}
    (hT : ∀ φ : 𝓓(Ω, E), T (postcompCLM o.volumeFormL.curryLeft φ) =
      ∫ x, divergenceCLM φ x * u x ∂volume) :
    mass T = TauCeti.totalVariationOn volume Ω u := by
  let e := o.volumeFormContractionLinearIsometryEquiv
  have hC : (postcompCLM e.toContinuousLinearEquiv.toContinuousLinearMap :
      𝓓(Ω, E) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) = postcompCLM o.volumeFormL.curryLeft := by
    ext φ x v
    simp [e]
  rw [← mass_comp_postcompCLM_linearIsometryEquiv T e, ← ContinuousLinearMap.coe_comp, hC]
  rw [← localMass_univ, localMass_eq_iSup_ofReal_apply, TauCeti.totalVariationOn_def]
  simp only [subset_univ, iSup_pos]
  exact iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal (hT φ)

end Orientation
