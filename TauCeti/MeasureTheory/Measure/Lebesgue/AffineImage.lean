/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.Haar.ContinuousMulEquiv
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.ConditionalProbability

/-!
# Haar measure on an affine image

An affine bijection `f : F ≃ᵃ[𝕜] G` between finite-dimensional normed spaces over a locally compact
field `𝕜`, such as `ℝ` or `ℂ`, sends an additive Haar measure `μ` on `F` to a positive finite
multiple of any additive Haar measure `ν` on `G`
(`AffineEquiv.exists_map_addHaar_eq_smul_addHaar`). Conditioning on a set removes the constant: `f`
sends the conditioned measure `μ[|s]` to `ν[|f '' s]` (`AffineEquiv.map_cond_addHaar`). When
`0 < μ s < ∞` these are the uniform probability measures on `s` and on `f '' s`.

If `f` preserves the measure of a single set of positive finite measure, then the constant is `1`,
so `f` is measure preserving (`AffineEquiv.measurePreserving_of_addHaar_image_eq`). An affine map of
a real space to itself, not assumed bijective, which preserves the measure of such a set has a
linear part of determinant `±1` (`AffineMap.abs_det_linear_eq_one_of_addHaar_image_eq`).
None of these statements needs `s` to be measurable.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AffineEquiv

variable {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [MeasurableSpace G] [BorelSpace G]

/-- An affine bijection of finite-dimensional normed spaces over a complete field is a measurable
embedding. -/
theorem measurableEmbedding_of_finiteDimensional [CompleteSpace 𝕜] (f : F ≃ᵃ[𝕜] G) :
    MeasurableEmbedding f :=
  f.toContinuousAffineEquiv.toHomeomorph.measurableEmbedding

variable [LocallyCompactSpace 𝕜]

/-- An affine bijection sends an additive Haar measure to a positive finite multiple of any additive
Haar measure on the target. -/
theorem exists_map_addHaar_eq_smul_addHaar (f : F ≃ᵃ[𝕜] G) (μ : Measure F) [μ.IsAddHaarMeasure]
    (ν : Measure G) [ν.IsAddHaarMeasure] : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ.map f = c • ν := by
  have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  have : FiniteDimensional 𝕜 G := f.linear.finiteDimensional
  have : ProperSpace G := FiniteDimensional.proper 𝕜 G
  let L : F ≃L[𝕜] G := f.linear.toContinuousLinearEquiv
  obtain ⟨c, hc, hL⟩ := L.toContinuousAddEquiv.exists_measurePreserving_smul μ ν
  have hf : ⇑f = fun x ↦ L.toContinuousAddEquiv x + f 0 :=
    funext fun x ↦ by simpa [L] using f.map_vadd 0 x
  refine ⟨c, ENNReal.coe_ne_zero.2 hc.ne', ENNReal.coe_ne_top, ?_⟩
  rw [hf, Measure.coe_nnreal_smul]
  exact (hL.add_right _ (f 0)).map_eq

/-- An affine bijection sends an additive Haar measure conditioned on a set to any additive Haar
measure of the target conditioned on the image of the set. For a set of positive finite measure,
these are the uniform probability measures on the set and on its image. -/
theorem map_cond_addHaar (f : F ≃ᵃ[𝕜] G) (μ : Measure F) [μ.IsAddHaarMeasure]
    (ν : Measure G) [ν.IsAddHaarMeasure] (s : Set F) : μ[|s].map f = ν[|f '' s] := by
  have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  obtain ⟨c, hc0, hc, hmap⟩ := f.exists_map_addHaar_eq_smul_addHaar μ ν
  rw [f.measurableEmbedding_of_finiteDimensional.map_cond, hmap, cond_smul hc0 hc]

/-- An affine bijection which preserves the measure of one set of positive finite measure, for
additive Haar measures on the source and the target, is measure preserving. -/
theorem measurePreserving_of_addHaar_image_eq (f : F ≃ᵃ[𝕜] G) {μ : Measure F}
    [μ.IsAddHaarMeasure] {ν : Measure G} [ν.IsAddHaarMeasure] {s : Set F} (h0 : μ s ≠ 0)
    (htop : μ s ≠ ∞) (hs : ν (f '' s) = μ s) : MeasurePreserving f μ ν := by
  have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  have : FiniteDimensional 𝕜 G := f.linear.finiteDimensional
  have : ProperSpace G := FiniteDimensional.proper 𝕜 G
  have hf := f.measurableEmbedding_of_finiteDimensional
  obtain ⟨c, hc0, hc, hmap⟩ := f.exists_map_addHaar_eq_smul_addHaar μ ν
  have : (μ.map f).IsAddHaarMeasure := hmap ▸ Measure.IsAddHaarMeasure.smul ν hc0 hc
  have hmaps : μ.map f (f '' s) = μ s := by rw [hf.map_apply, preimage_image_eq s f.injective]
  exact ⟨hf.measurable, Measure.isAddLeftInvariant_eq_of_apply_eq _ _ (hs ▸ h0) (hs ▸ htop)
    (hmaps.trans hs.symm)⟩

end AffineEquiv

/-- An affine map of a finite-dimensional real normed space to itself which preserves the additive
Haar measure of one set of positive finite measure has a linear part of determinant `±1`. -/
theorem AffineMap.abs_det_linear_eq_one_of_addHaar_image_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (f : F →ᵃ[ℝ] F)
    {μ : Measure F} [μ.IsAddHaarMeasure] {s : Set F} (h0 : μ s ≠ 0) (htop : μ s ≠ ∞)
    (hs : μ (f '' s) = μ s) : |LinearMap.det f.linear| = 1 := by
  rwa [Measure.addHaar_image_affineMap, ENNReal.mul_eq_right h0 htop, ENNReal.ofReal_eq_one] at hs
