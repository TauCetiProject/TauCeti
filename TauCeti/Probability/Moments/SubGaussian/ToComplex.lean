/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Probability.Moments.SubGaussian.Vector
import TauCeti.MeasureTheory.Integral.Bochner.ToComplex

/-!
# Sub-Gaussian families under the embedding of a field into `ℂ`

Let `𝕜` be `ℝ` or `ℂ`. The canonical embedding `TauCeti.toComplexStarAlgHom 𝕜` into `ℂ` preserves
independence, second absolute moments and directional sub-Gaussian bounds. This reduces statements
on families of real or complex sub-Gaussian variables to complex ones.

## Main results

* `TauCeti.hasLaw_and_iIndepFun_and_isSubgaussianVector_toComplexStarAlgHom`: independent
  sub-Gaussian variables with a common law of unit second absolute moment keep these properties.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

/-- **Complexification of a sub-Gaussian family.** Let `x` be a family of independent real or
complex variables with a common law of unit second absolute moment that is sub-Gaussian in every
direction. Then the images of the variables under the canonical embedding into `ℂ` have the same
properties. -/
theorem hasLaw_and_iIndepFun_and_isSubgaussianVector_toComplexStarAlgHom {𝕜 ι Ω : Type*} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSpace Ω] {P : Measure Ω} {K : ℝ≥0}
    {x : ι → Ω → 𝕜} {ν : Measure 𝕜}
    (hx : ∀ i, HasLaw (x i) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν) :
    (∀ i, HasLaw (fun ω ↦ toComplexStarAlgHom 𝕜 (x i ω)) (ν.map (toComplexStarAlgHom 𝕜)) P) ∧
      iIndepFun (fun i ω ↦ toComplexStarAlgHom 𝕜 (x i ω)) P ∧
      ∫ z, ‖z‖ ^ 2 ∂ν.map (toComplexStarAlgHom 𝕜) = 1 ∧
      ∀ i, IsSubgaussianVector (fun ω ↦ toComplexStarAlgHom 𝕜 (x i ω)) K P := by
  have hiso := isometry_toComplexStarAlgHom 𝕜
  have hf : Measurable (toComplexStarAlgHom 𝕜) := hiso.continuous.measurable
  exact ⟨fun i ↦ (hasLaw_map hf.aemeasurable).fun_comp (hx i), hindep.comp (fun _ ↦ _) fun _ ↦ hf,
    (integral_comp_norm_map_toComplexStarAlgHom ν (· ^ 2)).trans hvar, fun i ↦
      ((hx i).isSubgaussianVector_id_iff.1 (isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.2
        hsub)).linearIsometry_comp ⟨(toComplexStarAlgHom 𝕜).toAlgHom.toLinearMap,
          hiso.norm_map_of_map_zero (map_zero _)⟩⟩

end TauCeti
