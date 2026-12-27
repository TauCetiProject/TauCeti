/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals against the image of a measure under the embedding of a field into `ℂ`

Let `𝕜` be `ℝ` or `ℂ`, and let `μ` be a measure on `𝕜`. The image of `μ` under the canonical
embedding `TauCeti.toComplexStarAlgHom 𝕜` into `ℂ` has the mean of `μ`, and the integrals of
functions of the modulus do not change. So a law on `𝕜` of mean zero and unit second absolute moment
becomes such a law on `ℂ`. This reduces statements on real or complex random variables to complex
ones.

## Main results

* `TauCeti.integral_id_map_toComplexStarAlgHom`: the mean of the image.
* `TauCeti.integral_comp_norm_map_toComplexStarAlgHom`: the integrals of functions of the modulus.
-/

public section

open MeasureTheory

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- The mean of the image of a measure on `𝕜` under the canonical embedding into `ℂ` is the image of
the mean. -/
theorem integral_id_map_toComplexStarAlgHom (μ : Measure 𝕜) :
    ∫ z, z ∂μ.map (toComplexStarAlgHom 𝕜) = toComplexStarAlgHom 𝕜 (∫ z, z ∂μ) := by
  have hiso := isometry_toComplexStarAlgHom 𝕜
  -- The embedding as a linear isometry, which commutes with integrals.
  let e : 𝕜 →ₗᵢ[ℝ] ℂ := (toComplexStarAlgHom 𝕜).toAlgHom.toLinearMap.toLinearIsometry hiso
  have he (z : 𝕜) : e z = toComplexStarAlgHom 𝕜 z := rfl
  rw [hiso.isClosedEmbedding.measurableEmbedding.integral_map]
  simp only [← he]
  exact e.integral_comp_comm fun z ↦ z

/-- The canonical embedding of `𝕜` into `ℂ` preserves the integrals of functions of the modulus. -/
theorem integral_comp_norm_map_toComplexStarAlgHom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure 𝕜) (g : ℝ → E) :
    ∫ z, g ‖z‖ ∂μ.map (toComplexStarAlgHom 𝕜) = ∫ z, g ‖z‖ ∂μ := by
  have hiso := isometry_toComplexStarAlgHom 𝕜
  rw [hiso.isClosedEmbedding.measurableEmbedding.integral_map]
  simp only [hiso.norm_map_of_map_zero (map_zero _)]

end TauCeti
