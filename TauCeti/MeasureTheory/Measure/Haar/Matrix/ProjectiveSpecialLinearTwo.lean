/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Matrix.SpecialLinearTwo
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Group.Cocompact

/-!
# Haar measure on `PSL(2, ℝ)`

The projective special linear group `PSL(2, ℝ) = SL(2, ℝ) ⧸ {±1}` carries the quotient
σ-algebra, which is its Borel σ-algebra (`Matrix.ProjectiveSpecialLinearGroup.instBorelSpace`).
The centre `{±1}` of `SL(2, ℝ)` is finite and hence compact, so the projection
`SL(2, ℝ) → PSL(2, ℝ)` is proper and carries the Haar measure of `SL(2, ℝ)`
(`Matrix.SpecialLinearGroup.instMeasureSpaceSL2R`) to a Haar measure on `PSL(2, ℝ)`. This file
takes that push-forward as the Haar measure of `PSL(2, ℝ)`. The orbit map `g ↦ g • i` of
`SL(2, ℝ)` factors through `PSL(2, ℝ)`, so this normalization makes the orbit map of `PSL(2, ℝ)`
push its Haar measure forward to the hyperbolic area `dx dy / y²` of `ℍ`.

## Main definitions

* `Matrix.ProjectiveSpecialLinearGroup.instMeasureSpacePSL2R`: the Haar measure on `PSL(2, ℝ)`,
  the push-forward of the Haar measure of `SL(2, ℝ)`.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.instIsHaarMeasurePSL2R`: the measure is a left Haar measure.
* `Matrix.ProjectiveSpecialLinearGroup.measurePreserving_smul_I`,
  `Matrix.ProjectiveSpecialLinearGroup.volume_preimage_smul_I`: the orbit map `g ↦ g • i` pushes
  the Haar measure forward to the hyperbolic area of `ℍ`.

## References

* Frederick M. Goodman, Pierre de la Harpe, Vaughan F. R. Jones, *Coxeter Graphs and Towers of
  Algebras*, Springer, 1989, §3.3.
-/

public section

noncomputable section

open MeasureTheory Measure Set UpperHalfPlane
open UpperHalfPlane (I)
open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **The Haar measure of `PSL(2, ℝ)`**: the push-forward of the Haar measure of `SL(2, ℝ)` along
the projection, normalized so that the orbit map `g ↦ g • i` pushes it forward to the hyperbolic
area of `ℍ` (`Matrix.ProjectiveSpecialLinearGroup.volume_preimage_smul_I`). -/
instance instMeasureSpacePSL2R : MeasureSpace PSL(2, ℝ) where
  volume := (volume : Measure SL(2, ℝ)).map QuotientGroup.mk

/-- The Haar measure of `PSL(2, ℝ)` is the push-forward of the Haar measure of `SL(2, ℝ)`. -/
theorem volume_psl2r_eq :
    (volume : Measure PSL(2, ℝ)) = (volume : Measure SL(2, ℝ)).map QuotientGroup.mk :=
  rfl

/-- The measure of `PSL(2, ℝ)` is a left Haar measure: the projection is proper since the centre
of `SL(2, ℝ)` is compact. -/
instance instIsHaarMeasurePSL2R : (volume : Measure PSL(2, ℝ)).IsHaarMeasure :=
  isHaarMeasure_map _ (QuotientGroup.mk' _) QuotientGroup.continuous_mk QuotientGroup.mk_surjective
    (isProperMap_iff_tendsto_cocompact.mp
      (QuotientGroup.isProperMap_mk_of_isCompact SpecialLinearGroup.isCompact_center)).2

/-- An orbit map of `PSL(2, ℝ)` on `ℍ` lifts along the projection to the orbit map of
`SL(2, ℝ)`. -/
private theorem smul_comp_mk (τ : ℍ) :
    (fun g : PSL(2, ℝ) ↦ g • τ) ∘ QuotientGroup.mk = fun g : SL(2, ℝ) ↦ g • τ :=
  funext fun g ↦ pslMk_smul g τ

/-- The orbit map `g ↦ g • i` is measure preserving from the Haar measure of `PSL(2, ℝ)` to the
hyperbolic area of `ℍ`: it lifts to the orbit map of `SL(2, ℝ)`. -/
theorem measurePreserving_smul_I :
    MeasurePreserving (fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I) volume volume := by
  have hm : Measurable fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I := measurable_from_quotient.2 <| by
    rw [smul_comp_mk]
    exact SpecialLinearGroup.measurePreserving_smul_I.measurable
  refine ⟨hm, ?_⟩
  rw [volume_psl2r_eq, Measure.map_map hm QuotientGroup.measurable_coe, smul_comp_mk]
  exact SpecialLinearGroup.measurePreserving_smul_I.map_eq

/-- **The orbit map `g ↦ g • i` of `PSL(2, ℝ)` is measure preserving.** The Haar measure of the
preimage in `PSL(2, ℝ)` of any set `E ⊆ ℍ` is the hyperbolic area of `E`. -/
theorem volume_preimage_smul_I (E : Set ℍ) :
    volume ((· • UpperHalfPlane.I) ⁻¹' E : Set PSL(2, ℝ)) = volume E := by
  refine le_antisymm ?_ ?_
  · have := le_map_apply (μ := volume) measurePreserving_smul_I.measurable.aemeasurable E
    rwa [measurePreserving_smul_I.map_eq] at this
  · have := le_map_apply (μ := (volume : Measure SL(2, ℝ)))
      QuotientGroup.measurable_coe.aemeasurable ((· • UpperHalfPlane.I) ⁻¹' E : Set PSL(2, ℝ))
    rwa [← preimage_comp, smul_comp_mk, SpecialLinearGroup.volume_preimage_smul_I,
      ← volume_psl2r_eq] at this

end Matrix.ProjectiveSpecialLinearGroup
