/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Constructions.BorelSpace.AffineEquiv
import TauCeti.MeasureTheory.Measure.Haar.ContinuousMulEquiv
import TauCeti.MeasureTheory.Measure.Haar.Unique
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
so `f` is measure preserving (`AffineEquiv.measurePreserving_of_addHaar_image_eq`). If
`ν (f '' s) = μ s` is only assumed finite, then `f` still carries `μ.restrict s` to
`ν.restrict (f '' s)` (`AffineEquiv.map_restrict_addHaar_of_image_eq`). None of these statements
needs `s` to be measurable. Isotropic position of convex bodies is transported along these
identities from isotropic position of probability measures.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AffineEquiv

variable {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [MeasurableSpace G] [BorelSpace G]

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

/-- An affine bijection `f` which preserves the finite measure of a set `s`, for additive Haar
measures `μ` and `ν` on the source and the target, carries `μ.restrict s` to `ν.restrict (f '' s)`.
The measure of `s` may be `0`. -/
theorem map_restrict_addHaar_of_image_eq (f : F ≃ᵃ[𝕜] G) {μ : Measure F} [μ.IsAddHaarMeasure]
    {ν : Measure G} [ν.IsAddHaarMeasure] {s : Set F} (htop : μ s ≠ ∞) (hs : ν (f '' s) = μ s) :
    (μ.restrict s).map f = ν.restrict (f '' s) := by
  have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  rw [← measure_smul_cond htop,
    Measure.map_smul _ f.measurableEmbedding_of_finiteDimensional.measurable.aemeasurable,
    f.map_cond_addHaar μ ν, ← hs, measure_smul_cond (hs ▸ htop)]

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
