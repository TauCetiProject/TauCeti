/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
-- Proof-only: a product measure is right invariant iff both factors are.
import TauCeti.MeasureTheory.Group.Measure

/-!
# Haar measures and isomorphisms of topological groups

Let `e : G ≃ₜ* H` be an isomorphism of topological groups, with `H` second countable and locally
compact. The pushforward along `e` of a Haar measure on `G` is a Haar measure on `H`, so by
uniqueness of Haar measure `e` carries any Haar measure `ν` on `G` to a positive multiple of any
Haar measure `μ` on `H`. Consequently a property of a subgroup and a Haar measure that does not
depend on the Haar measure, such as being a lattice, holds for a subgroup `Γ` of `G` exactly when
it holds for `e(Γ)`, as soon as `e` and its inverse transport it for the image measures.

If `G = G₁ × G₂` with both factors second countable and locally compact, and every Haar measure
on `H` is right invariant (`H` is unimodular), then so is every Haar measure on `G₁` and on `G₂`:
the product `ν₁ × ν₂` is right invariant, as its pushforward is, and the factors of a right
invariant product are right invariant.

## Main results

* `ContinuousMulEquiv.exists_measurePreserving_smul`: `e` carries `ν` to `c • μ` for some
  `c > 0`. The additive version is `ContinuousAddEquiv.exists_measurePreserving_smul`.
* `ContinuousMulEquiv.map_iff_of_isHaarMeasure`: the transport principle for properties of a
  subgroup that do not depend on the Haar measure. The additive version is
  `ContinuousAddEquiv.map_iff_of_isAddHaarMeasure`.
* `ContinuousMulEquiv.isMulRightInvariant_of_prod`: the factors of a group isomorphic to a
  unimodular group are unimodular. The additive version is
  `ContinuousAddEquiv.isAddRightInvariant_of_prod`.

## Attribution

Extracted from `New.Grading.exists_measurePreserving_besselProdEquiv` and
`New.Grading.isMulRightInvariant_haar_besselReal` in
`src/Lib/Weil/Periods/RealAndFinitePoints.lean` of leanprover-community/riemann-hypothesis at
commit `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from
https://github.com/lsernau/grh-lean, where they are stated for the adelic Bessel group only.
-/

public section

open MeasureTheory MeasureTheory.Measure

namespace ContinuousMulEquiv

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H]

/-- An isomorphism of topological groups `e : G ≃ₜ* H` carries a Haar measure `ν` on `G` to
`c • μ` for a Haar measure `μ` on `H` and some `c > 0`. -/
@[to_additive /-- An isomorphism of topological additive groups `e : G ≃ₜ+ H` carries an
additive Haar measure `ν` on `G` to `c • μ` for an additive Haar measure `μ` on `H` and some
`c > 0`. -/]
theorem exists_measurePreserving_smul [LocallyCompactSpace H] [SecondCountableTopology H]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] (e : G ≃ₜ* H) (ν : Measure G) (μ : Measure H) [ν.IsHaarMeasure]
    [μ.IsHaarMeasure] :
    ∃ c : NNReal, 0 < c ∧ MeasurePreserving e ν (c • μ) :=
  have : (ν.map e).IsHaarMeasure := e.isHaarMeasure_map ν
  ⟨haarScalarFactor (ν.map e) μ, haarScalarFactor_pos_of_isHaarMeasure _ _,
    e.continuous.measurable, isMulLeftInvariant_eq_smul _ μ⟩

/-- **Transport of properties independent of the Haar measure.** Let `P` and `P'` be properties of
a subgroup and a measure, on `G` and on `H`, such as being a lattice. If an isomorphism `e` and
its inverse transport them for the image measures (`map`, `map_symm`), and neither depends on the
choice of Haar measure (`congr`, `congr'`), then `P'` holds for `e(Γ)` exactly when `P` holds for
`Γ`, for arbitrary Haar measures on the two groups. The countability and compactness assumptions
are made on `G` only, and are available on `H` in `congr'`. -/
@[to_additive /-- **Transport of properties independent of the additive Haar measure.** Let `P` and
`P'` be properties of an additive subgroup and a measure, on `G` and on `H`. If an isomorphism `e`
and its inverse transport them for the image measures (`map`, `map_symm`), and neither depends on
the choice of additive Haar measure (`congr`, `congr'`), then `P'` holds for `e(Γ)` exactly when `P`
holds for `Γ`, for arbitrary additive Haar measures on the two groups. The countability and
compactness assumptions are made on `G` only, and are available on `H` in `congr'`. -/]
theorem map_iff_of_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (e : G ≃ₜ* H) {Γ : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure] {ν : Measure H}
    [ν.IsHaarMeasure] {P : Subgroup G → Measure G → Prop} {P' : Subgroup H → Measure H → Prop}
    (map : P Γ μ → P' (Γ.map (e : G →* H)) (μ.map e))
    (map_symm : P' (Γ.map (e : G →* H)) ν →
      P ((Γ.map (e : G →* H)).map (e.symm : H →* G)) (ν.map e.symm))
    (congr : ∀ {ρ : Measure G} [ρ.IsHaarMeasure], P Γ ρ → P Γ μ)
    (congr' : ∀ [LocallyCompactSpace H] [SecondCountableTopology H] {ρ : Measure H}
      [ρ.IsHaarMeasure], P' (Γ.map (e : G →* H)) ρ → P' (Γ.map (e : G →* H)) ν) :
    P' (Γ.map (e : G →* H)) ν ↔ P Γ μ := by
  have : LocallyCompactSpace H := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology H := e.symm.toHomeomorph.secondCountableTopology
  have := e.isHaarMeasure_map μ
  have := e.symm.isHaarMeasure_map ν
  have he : (Γ.map (e : G →* H)).map (e.symm : H →* G) = Γ :=
    (Subgroup.map_symm_eq_iff_map_eq (e := e.toMulEquiv) Γ).mpr rfl
  exact ⟨fun h ↦ congr (he ▸ map_symm h), fun h ↦ congr' (map h)⟩

/-- If `G₁ × G₂ ≃ₜ* H` and every Haar measure on `H` is right invariant, then so is every Haar
measure on `G₁` and on `G₂`. -/
@[to_additive /-- If `G₁ × G₂ ≃ₜ+ H` and every additive Haar measure on `H` is right invariant,
then so is every additive Haar measure on `G₁` and on `G₂`. -/]
theorem isMulRightInvariant_of_prod {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [IsTopologicalGroup G₂] [LocallyCompactSpace G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂] (e : G₁ × G₂ ≃ₜ* H)
    (hH : ∀ (μ : Measure H) [μ.IsHaarMeasure], μ.IsMulRightInvariant)
    (ν₁ : Measure G₁) (ν₂ : Measure G₂) [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure] :
    ν₁.IsMulRightInvariant ∧ ν₂.IsMulRightInvariant := by
  have : ((ν₁.prod ν₂).map e).IsHaarMeasure := e.isHaarMeasure_map _
  have := hH ((ν₁.prod ν₂).map e)
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have : (ν₁.prod ν₂).IsMulRightInvariant := by
    rw [← hemb.comap_map (ν₁.prod ν₂)]
    exact IsMulRightInvariant.comap _ (f := e.toMulEquiv.toMonoidHom) hemb
  obtain ⟨U, -, -, hU₀, hU⟩ := ν₁.exists_subset_measure_lt_top MeasurableSet.univ
    (measure_univ_pos.2 (NeZero.ne _))
  obtain ⟨W, -, -, hW₀, hW⟩ := ν₂.exists_subset_measure_lt_top MeasurableSet.univ
    (measure_univ_pos.2 (NeZero.ne _))
  exact (isMulRightInvariant_prod_iff (fun a ↦ (measurable_mul_const a).aemeasurable)
    (fun b ↦ (measurable_mul_const b).aemeasurable) ⟨U, hU₀.ne', hU.ne⟩ ⟨W, hW₀.ne', hW.ne⟩).1 this

end ContinuousMulEquiv
