/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Data.Set.Restrict
public import TauCeti.Dynamics.Ergodic.Factor
public import TauCeti.MeasureTheory.MeasurableSpace.Embedding
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
public import TauCeti.MeasureTheory.Measure.Subtype
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Isomorphism of measure-preserving systems mod 0

Two systems `T : X → X` on `(X, μ)` and `S : Y → Y` on `(Y, ν)` are *isomorphic mod 0* when, after
discarding null sets, they are conjugate by a measure-preserving bijection. Here an
`IsomorphismModNull T μ S ν` records measurable conull sets `X₀ ⊆ X`, `Y₀ ⊆ Y` invariant under `T`
and `S`, and measure-preserving maps `X → Y`, `Y → X` that restrict to mutually inverse bijections
`X₀ ≃ Y₀` and conjugate `T` to `S` on `X₀`. The restricted bijection is a measurable equivalence
`X₀ ≃ᵐ Y₀` preserving the restricted measures and conjugating the restrictions of `T` and `S`
(`IsomorphismModNull.toMeasurableEquiv`); recording it through maps on the whole spaces makes the
composition of isomorphisms a matter of intersecting conull sets.

Conversely, such a measurable equivalence `X₀ ≃ᵐ Y₀` gives an isomorphism mod 0 by extending
the two maps by constants off the conull sets (`IsomorphismModNull.ofMeasurableEquivRestrict`).
This needs `X` and `Y` nonempty: when `Y` is empty, `X` is not and both measures vanish, the empty
sets `X₀ = Y₀ = ∅` are conull and `∅ ≃ᵐ ∅`, but there is no map `X → Y`, so the systems are not
isomorphic mod 0 in the sense of `IsIsomorphicModNull`.

## Main definitions

* `TauCeti.IsomorphismModNull T μ S ν`: an isomorphism mod 0 of the two systems.
* `TauCeti.IsIsomorphicModNull T μ S ν`: there is an isomorphism mod 0.

## Main results

* `TauCeti.IsIsomorphicModNull.refl`, `.symm`, `.trans`: isomorphism mod 0 is an equivalence
  relation.
* `TauCeti.IsomorphismModNull.ofMeasurableEquiv`: a measure-preserving conjugacy `X ≃ᵐ Y` is an
  isomorphism mod 0.
* `TauCeti.IsomorphismModNull.toMeasurableEquiv`: the measurable equivalence `X₀ ≃ᵐ Y₀` of the
  conull invariant sets, which preserves the restricted measures
  (`IsomorphismModNull.measurePreserving_toMeasurableEquiv`) and conjugates the restricted systems
  (`IsomorphismModNull.toMeasurableEquiv_restrict`).
* `TauCeti.IsomorphismModNull.ofMeasurableEquivRestrict`: conversely, for nonempty `X` and `Y`, a
  measurable equivalence of conull invariant sets preserving the restricted measures and
  conjugating the restricted systems gives an isomorphism mod 0.
* `TauCeti.IsomorphismModNull.isFactorMap`, `TauCeti.IsomorphismModNull.isFactorMap_invFun`: the
  forward and inverse maps of an isomorphism mod 0 are factor maps.
* `TauCeti.IsIsomorphicModNull.ergodic_iff`: for measurable `T` and `S`, ergodicity is invariant
  under isomorphism mod 0.
* `TauCeti.IsomorphismModNull.toMod0MeasureIso`: the maps of an isomorphism mod 0 are a
  `TauCeti.Mod0MeasureIso`.
* `TauCeti.exists_isomorphismModNull_of_ae`, `TauCeti.isIsomorphicModNull_iff_exists_ae`: for a
  quasi-measure-preserving `T`, isomorphism mod 0 is the existence of a
  `TauCeti.Mod0MeasureIso` (measure-preserving maps inverse almost everywhere) conjugating `T` to
  `S` almost everywhere. The conjugacy transfers quasi-measure-preservation to `S`
  (`MeasureTheory.QuasiMeasurePreserving.of_comp_ae_eq`), and the conull sets are built from
  `MeasureTheory.QuasiMeasurePreserving.exists_measurableSet_mapsTo_of_ae`: an invariant conull
  `X₁` where `g ∘ f = id` and `f ∘ T = S ∘ f`, an invariant conull `Y₀` where `f ∘ g = id` and
  `g` lands in `X₁`, and `X₁ ∩ f ⁻¹' Y₀`
  (`MeasureTheory.QuasiMeasurePreserving.exists_measurableSet_invOn`).
* `TauCeti.IsFactorMap.isFactorMap_invFun_of_measurableEmbedding`: the left inverse of a factor map
  that is a measurable embedding is a factor map, and it is a right inverse almost everywhere
  (`MeasurableEmbedding.comp_invFun_ae_eq_id_of_measurePreserving`).
* `TauCeti.isIsomorphicModNull_restrict_of_ae_mem`: a system is isomorphic mod 0 to its
  restriction to an invariant nonempty measurable set of full measure, with the pulled-back
  measure. The left inverse of the inclusion is the factor map
  (`TauCeti.isFactorMap_invFun_restrict_of_ae_mem`), and the restriction of a measure-preserving
  system preserves the pulled-back measure (`TauCeti.measurePreserving_restrict_of_ae_mem`).
* `TauCeti.measurePreserving_restrictInvariant`, `TauCeti.isFactorMap_subtypeVal_restrictInvariant`,
  `TauCeti.ergodic_restrictInvariant_iff`: the restriction of a measure-preserving automorphism to
  an invariant measurable set preserves the pulled-back measure; if the set is conull, its inclusion
  is a factor map, and the restriction is ergodic exactly when the automorphism is.
* `TauCeti.not_isIsomorphicModNull_id_not`: on two points of equal mass the identity and the
  swap are not isomorphic mod 0 (the swap is ergodic, the identity is not), although both preserve
  the measure.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Chapter 2.
-/

public section

namespace TauCeti

open MeasureTheory Function Set

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {T : X → X} {S : Y → Y} {R : Z → Z}

/-- An isomorphism mod 0 from the system `T` on `(X, μ)` to the system `S` on `(Y, ν)`: measurable
conull sets `source ⊆ X`, `target ⊆ Y` invariant under `T` and `S`, and measure-preserving maps
`toFun : X → Y`, `invFun : Y → X` restricting to mutually inverse bijections between `source` and
`target`, with `toFun ∘ T = S ∘ toFun` on `source`. -/
@[ext]
structure IsomorphismModNull (T : X → X) (μ : Measure X) (S : Y → Y) (ν : Measure Y) where
  /-- The forward map. -/
  toFun : X → Y
  /-- The inverse map. -/
  invFun : Y → X
  /-- The conull invariant set of `X` on which `toFun` is a bijection. -/
  source : Set X
  /-- The conull invariant set of `Y` on which `invFun` is a bijection. -/
  target : Set Y
  /-- The source is measurable. -/
  measurableSet_source : MeasurableSet source
  /-- The target is measurable. -/
  measurableSet_target : MeasurableSet target
  /-- The source is conull. -/
  measure_compl_source : μ sourceᶜ = 0
  /-- The target is conull. -/
  measure_compl_target : ν targetᶜ = 0
  /-- The source is invariant under `T`. -/
  mapsTo_source : MapsTo T source source
  /-- The target is invariant under `S`. -/
  mapsTo_target : MapsTo S target target
  /-- The forward map sends the source to the target. -/
  mapsTo_toFun : MapsTo toFun source target
  /-- The inverse map sends the target to the source. -/
  mapsTo_invFun : MapsTo invFun target source
  /-- The inverse map is a left inverse on the source. -/
  invFun_toFun : ∀ x ∈ source, invFun (toFun x) = x
  /-- The inverse map is a right inverse on the target. -/
  toFun_invFun : ∀ y ∈ target, toFun (invFun y) = y
  /-- The forward map is measure-preserving. -/
  measurePreserving_toFun : MeasurePreserving toFun μ ν
  /-- The inverse map is measure-preserving. -/
  measurePreserving_invFun : MeasurePreserving invFun ν μ
  /-- The forward map conjugates `T` to `S` on the source. -/
  toFun_comp : ∀ x ∈ source, toFun (T x) = S (toFun x)

/-- The systems `T` on `(X, μ)` and `S` on `(Y, ν)` are isomorphic mod 0: there is an
`IsomorphismModNull T μ S ν`. -/
def IsIsomorphicModNull (T : X → X) (μ : Measure X) (S : Y → Y) (ν : Measure Y) : Prop :=
  Nonempty (IsomorphismModNull T μ S ν)

namespace IsomorphismModNull

/-- An isomorphism mod 0 shows that the two systems are isomorphic mod 0. -/
theorem isIsomorphicModNull (e : IsomorphismModNull T μ S ν) : IsIsomorphicModNull T μ S ν :=
  ⟨e⟩

/-- The inverse map conjugates `S` to `T` on the target. -/
theorem invFun_comp (e : IsomorphismModNull T μ S ν) {y : Y} (hy : y ∈ e.target) :
    e.invFun (S y) = T (e.invFun y) := by
  have hx := e.mapsTo_invFun hy
  rw [← e.invFun_toFun _ (e.mapsTo_source hx), e.toFun_comp _ hx, e.toFun_invFun _ hy]

/-- The identity isomorphism mod 0 of a system. -/
@[expose, simps]
protected def refl (T : X → X) (μ : Measure X) : IsomorphismModNull T μ T μ where
  toFun := id
  invFun := id
  source := univ
  target := univ
  measurableSet_source := .univ
  measurableSet_target := .univ
  measure_compl_source := by simp
  measure_compl_target := by simp
  mapsTo_source := mapsTo_univ _ _
  mapsTo_target := mapsTo_univ _ _
  mapsTo_toFun := mapsTo_univ _ _
  mapsTo_invFun := mapsTo_univ _ _
  invFun_toFun _ _ := rfl
  toFun_invFun _ _ := rfl
  measurePreserving_toFun := .id μ
  measurePreserving_invFun := .id μ
  toFun_comp _ _ := rfl

/-- The inverse of an isomorphism mod 0. -/
@[expose, simps]
protected def symm (e : IsomorphismModNull T μ S ν) : IsomorphismModNull S ν T μ where
  toFun := e.invFun
  invFun := e.toFun
  source := e.target
  target := e.source
  measurableSet_source := e.measurableSet_target
  measurableSet_target := e.measurableSet_source
  measure_compl_source := e.measure_compl_target
  measure_compl_target := e.measure_compl_source
  mapsTo_source := e.mapsTo_target
  mapsTo_target := e.mapsTo_source
  mapsTo_toFun := e.mapsTo_invFun
  mapsTo_invFun := e.mapsTo_toFun
  invFun_toFun := e.toFun_invFun
  toFun_invFun := e.invFun_toFun
  measurePreserving_toFun := e.measurePreserving_invFun
  measurePreserving_invFun := e.measurePreserving_toFun
  toFun_comp _ hy := e.invFun_comp hy

/-- Inverting an isomorphism mod 0 twice gives it back. -/
@[simp]
theorem symm_symm (e : IsomorphismModNull T μ S ν) : e.symm.symm = e :=
  rfl

/-- The composition of two isomorphisms mod 0. The new conull sets are the points of `source` whose
image lies in the second source, and the points of the second target whose inverse image lies in
`target`. -/
@[expose, simps]
protected def trans (e : IsomorphismModNull T μ S ν) (f : IsomorphismModNull S ν R ρ) :
    IsomorphismModNull T μ R ρ where
  toFun := f.toFun ∘ e.toFun
  invFun := e.invFun ∘ f.invFun
  source := e.source ∩ e.toFun ⁻¹' f.source
  target := f.target ∩ f.invFun ⁻¹' e.target
  measurableSet_source :=
    e.measurableSet_source.inter (e.measurePreserving_toFun.measurable f.measurableSet_source)
  measurableSet_target :=
    f.measurableSet_target.inter (f.measurePreserving_invFun.measurable e.measurableSet_target)
  measure_compl_source :=
    e.measurePreserving_toFun.quasiMeasurePreserving.measure_compl_inter_preimage_eq_zero
      e.measure_compl_source f.measure_compl_source
  measure_compl_target :=
    f.measurePreserving_invFun.quasiMeasurePreserving.measure_compl_inter_preimage_eq_zero
      f.measure_compl_target e.measure_compl_target
  mapsTo_source x hx :=
    ⟨e.mapsTo_source hx.1, by
      rw [mem_preimage, e.toFun_comp _ hx.1]
      exact f.mapsTo_source hx.2⟩
  mapsTo_target y hy :=
    ⟨f.mapsTo_target hy.1, by
      rw [mem_preimage, f.invFun_comp hy.1]
      exact e.mapsTo_target hy.2⟩
  mapsTo_toFun x hx :=
    ⟨f.mapsTo_toFun hx.2, by
      rw [mem_preimage, comp_apply, f.invFun_toFun _ hx.2]
      exact e.mapsTo_toFun hx.1⟩
  mapsTo_invFun y hy :=
    ⟨e.mapsTo_invFun hy.2, by
      rw [mem_preimage, comp_apply, e.toFun_invFun _ hy.2]
      exact f.mapsTo_invFun hy.1⟩
  invFun_toFun x hx := by
    simp only [comp_apply, f.invFun_toFun _ hx.2, e.invFun_toFun _ hx.1]
  toFun_invFun y hy := by
    simp only [comp_apply, e.toFun_invFun _ hy.2, f.toFun_invFun _ hy.1]
  measurePreserving_toFun := f.measurePreserving_toFun.comp e.measurePreserving_toFun
  measurePreserving_invFun := e.measurePreserving_invFun.comp f.measurePreserving_invFun
  toFun_comp x hx := by
    rw [comp_apply, comp_apply, e.toFun_comp _ hx.1, f.toFun_comp _ hx.2]

/-- A measure-preserving measurable equivalence conjugating `T` to `S` is an isomorphism mod 0,
with full source and target. -/
@[expose, simps]
def ofMeasurableEquiv (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (h : Semiconj e T S) :
    IsomorphismModNull T μ S ν where
  toFun := e
  invFun := e.symm
  source := univ
  target := univ
  measurableSet_source := .univ
  measurableSet_target := .univ
  measure_compl_source := by simp
  measure_compl_target := by simp
  mapsTo_source := mapsTo_univ _ _
  mapsTo_target := mapsTo_univ _ _
  mapsTo_toFun := mapsTo_univ _ _
  mapsTo_invFun := mapsTo_univ _ _
  invFun_toFun x _ := e.symm_apply_apply x
  toFun_invFun y _ := e.apply_symm_apply y
  measurePreserving_toFun := he
  measurePreserving_invFun := he.symm e
  toFun_comp x _ := h x

/-- The forward map of an isomorphism mod 0 is a factor map. -/
theorem isFactorMap (e : IsomorphismModNull T μ S ν) : IsFactorMap e.toFun T S μ ν :=
  .of_measure_compl_eq_zero e.measurePreserving_toFun e.measure_compl_source e.toFun_comp

/-- The inverse map of an isomorphism mod 0 is a factor map. -/
theorem isFactorMap_invFun (e : IsomorphismModNull T μ S ν) : IsFactorMap e.invFun S T ν μ :=
  e.symm.isFactorMap

/-- The forward map of an isomorphism mod 0 is measurable. -/
theorem measurable_toFun (e : IsomorphismModNull T μ S ν) : Measurable e.toFun :=
  e.measurePreserving_toFun.measurable

/-- The inverse map of an isomorphism mod 0 is measurable. -/
theorem measurable_invFun (e : IsomorphismModNull T μ S ν) : Measurable e.invFun :=
  e.measurePreserving_invFun.measurable

/-- The measurable equivalence between the conull invariant sets given by an isomorphism mod 0. -/
def toMeasurableEquiv (e : IsomorphismModNull T μ S ν) : e.source ≃ᵐ e.target where
  toFun := e.mapsTo_toFun.restrict
  invFun := e.mapsTo_invFun.restrict
  left_inv x := Subtype.ext (e.invFun_toFun x x.property)
  right_inv y := Subtype.ext (e.toFun_invFun y y.property)
  measurable_toFun := (e.measurable_toFun.comp measurable_subtypeVal).subtype_mk
  measurable_invFun := (e.measurable_invFun.comp measurable_subtypeVal).subtype_mk

/-- The measurable equivalence of an isomorphism mod 0 is the restriction of the forward map. -/
theorem coe_toMeasurableEquiv (e : IsomorphismModNull T μ S ν) :
    ⇑e.toMeasurableEquiv = e.mapsTo_toFun.restrict :=
  (rfl)

@[simp]
theorem coe_toMeasurableEquiv_apply (e : IsomorphismModNull T μ S ν) (x : e.source) :
    (e.toMeasurableEquiv x : Y) = e.toFun x :=
  (rfl)

@[simp]
theorem coe_toMeasurableEquiv_symm_apply (e : IsomorphismModNull T μ S ν) (y : e.target) :
    (e.toMeasurableEquiv.symm y : X) = e.invFun y :=
  (rfl)

/-- The measurable equivalence of an isomorphism mod 0 preserves the measures restricted to the
conull invariant sets. -/
theorem measurePreserving_toMeasurableEquiv (e : IsomorphismModNull T μ S ν) :
    MeasurePreserving e.toMeasurableEquiv (μ.comap (↑)) (ν.comap (↑)) := by
  refine ⟨e.toMeasurableEquiv.measurable, Measure.ext fun A hA ↦ ?_⟩
  have hA' : MeasurableSet ((↑) '' A : Set Y) :=
    (MeasurableEmbedding.subtypeVal e.measurableSet_target).measurableSet_image.mpr hA
  rw [Measure.map_apply e.toMeasurableEquiv.measurable hA,
    comap_subtypeVal_apply e.measurableSet_source,
    comap_subtypeVal_apply e.measurableSet_target,
    ← e.measurePreserving_toFun.measure_preimage hA'.nullMeasurableSet, coe_toMeasurableEquiv,
    e.mapsTo_toFun.image_val_preimage_restrict, inter_comm,
    measure_inter_conull e.measure_compl_source]

/-- The measurable equivalence of an isomorphism mod 0 conjugates the restrictions of the two
systems to the conull invariant sets. -/
theorem toMeasurableEquiv_restrict (e : IsomorphismModNull T μ S ν) (x : e.source) :
    e.toMeasurableEquiv (MapsTo.restrict T e.source e.source e.mapsTo_source x) =
      MapsTo.restrict S e.target e.target e.mapsTo_target (e.toMeasurableEquiv x) :=
  Subtype.ext (e.toFun_comp x x.property)

section OfMeasurableEquivRestrict

variable [Nonempty X] [Nonempty Y] {X₀ : Set X} {Y₀ : Set Y}
  (hX₀ : MeasurableSet X₀) (hY₀ : MeasurableSet Y₀) (hμ : μ X₀ᶜ = 0) (hν : ν Y₀ᶜ = 0)
  (hT : MapsTo T X₀ X₀) (hS : MapsTo S Y₀ Y₀) (e : X₀ ≃ᵐ Y₀)
  (he : MeasurePreserving e (μ.comap (↑)) (ν.comap (↑)))
  (h : Semiconj e (hT.restrict T X₀ X₀) (hS.restrict S Y₀ Y₀))

/-- An isomorphism mod 0 from a measurable equivalence `e : X₀ ≃ᵐ Y₀` of measurable conull
invariant sets that preserves the restricted measures and conjugates the restricted systems. The
maps of the whole spaces extend `e` and `e.symm` by constants. This is the converse of
`toMeasurableEquiv`; it needs `X` and `Y` nonempty, see the module docstring. -/
noncomputable def ofMeasurableEquivRestrict : IsomorphismModNull T μ S ν where
  toFun := extend (↑) (fun x ↦ (e x : Y)) fun _ ↦ Classical.arbitrary Y
  invFun := extend (↑) (fun y ↦ (e.symm y : X)) fun _ ↦ Classical.arbitrary X
  source := X₀
  target := Y₀
  measurableSet_source := hX₀
  measurableSet_target := hY₀
  measure_compl_source := hμ
  measure_compl_target := hν
  mapsTo_source := hT
  mapsTo_target := hS
  mapsTo_toFun x hx := by
    rw [extend_val_apply hx]
    exact (e ⟨x, hx⟩).property
  mapsTo_invFun y hy := by
    rw [extend_val_apply hy]
    exact (e.symm ⟨y, hy⟩).property
  invFun_toFun x hx := by
    rw [extend_val_apply hx, extend_val_apply (e ⟨x, hx⟩).property, Subtype.coe_eta,
      e.symm_apply_apply]
  toFun_invFun y hy := by
    rw [extend_val_apply hy, extend_val_apply (e.symm ⟨y, hy⟩).property, Subtype.coe_eta,
      e.apply_symm_apply]
  measurePreserving_toFun := he.extend_subtypeVal hX₀ hY₀ hμ hν measurable_const
  measurePreserving_invFun := (he.symm e).extend_subtypeVal hY₀ hX₀ hν hμ measurable_const
  toFun_comp x hx := by
    rw [extend_val_apply (hT hx), extend_val_apply hx]
    exact congrArg Subtype.val (h ⟨x, hx⟩)

/-- The source of `ofMeasurableEquivRestrict` is `X₀`. -/
@[simp]
theorem ofMeasurableEquivRestrict_source :
    (ofMeasurableEquivRestrict hX₀ hY₀ hμ hν hT hS e he h).source = X₀ :=
  (rfl)

/-- The target of `ofMeasurableEquivRestrict` is `Y₀`. -/
@[simp]
theorem ofMeasurableEquivRestrict_target :
    (ofMeasurableEquivRestrict hX₀ hY₀ hμ hν hT hS e he h).target = Y₀ :=
  (rfl)

/-- On the conull set `X₀`, the forward map of `ofMeasurableEquivRestrict` is `e`. -/
theorem ofMeasurableEquivRestrict_toFun_of_mem {x : X} (hx : x ∈ X₀) :
    (ofMeasurableEquivRestrict hX₀ hY₀ hμ hν hT hS e he h).toFun x = e ⟨x, hx⟩ :=
  extend_val_apply (g := fun x ↦ (e x : Y)) (j := fun _ ↦ Classical.arbitrary Y) hx

/-- On the conull set `Y₀`, the inverse map of `ofMeasurableEquivRestrict` is `e.symm`. -/
theorem ofMeasurableEquivRestrict_invFun_of_mem {y : Y} (hy : y ∈ Y₀) :
    (ofMeasurableEquivRestrict hX₀ hY₀ hμ hν hT hS e he h).invFun y = e.symm ⟨y, hy⟩ :=
  extend_val_apply (g := fun y ↦ (e.symm y : X)) (j := fun _ ↦ Classical.arbitrary X) hy

end OfMeasurableEquivRestrict

end IsomorphismModNull

/-- Two systems are isomorphic mod 0 exactly when there is an isomorphism mod 0 between them. -/
theorem isIsomorphicModNull_iff_nonempty :
    IsIsomorphicModNull T μ S ν ↔ Nonempty (IsomorphismModNull T μ S ν) :=
  Iff.rfl

namespace IsomorphismModNull

/-- The inverse map of an isomorphism mod 0 is a left inverse almost everywhere. -/
theorem invFun_comp_toFun_ae_eq (e : IsomorphismModNull T μ S ν) :
    e.invFun ∘ e.toFun =ᵐ[μ] id := by
  filter_upwards [mem_ae_iff.mpr e.measure_compl_source] with x hx using e.invFun_toFun x hx

/-- The inverse map of an isomorphism mod 0 is a right inverse almost everywhere. -/
theorem toFun_comp_invFun_ae_eq (e : IsomorphismModNull T μ S ν) :
    e.toFun ∘ e.invFun =ᵐ[ν] id :=
  e.symm.invFun_comp_toFun_ae_eq

/-- The maps of an isomorphism mod 0, as a measure-preserving isomorphism modulo null sets. -/
def toMod0MeasureIso (e : IsomorphismModNull T μ S ν) : Mod0MeasureIso X Y μ ν :=
  .ofMeasurePreserving e.measurePreserving_toFun e.measurePreserving_invFun
    e.invFun_comp_toFun_ae_eq e.toFun_comp_invFun_ae_eq

@[simp]
theorem toMod0MeasureIso_toFun (e : IsomorphismModNull T μ S ν) :
    e.toMod0MeasureIso.toFun = e.toFun :=
  Mod0MeasureIso.ofMeasurePreserving_toFun ..

@[simp]
theorem toMod0MeasureIso_invFun (e : IsomorphismModNull T μ S ν) :
    e.toMod0MeasureIso.invFun = e.invFun :=
  Mod0MeasureIso.ofMeasurePreserving_invFun ..

end IsomorphismModNull

/-- **Conull realization of an almost-everywhere isomorphism.** For a quasi-measure-preserving
system `T`, the maps of a measure-preserving isomorphism `e` modulo null sets with
`e.toFun ∘ T = S ∘ e.toFun` almost everywhere are the maps of an isomorphism mod 0 of the
systems. -/
theorem exists_isomorphismModNull_of_ae (hT : QuasiMeasurePreserving T μ μ)
    (e : Mod0MeasureIso X Y μ ν) (he : e.toFun ∘ T =ᵐ[μ] S ∘ e.toFun) :
    ∃ e' : IsomorphismModNull T μ S ν, e'.toFun = e.toFun ∧ e'.invFun = e.invFun := by
  have hS : QuasiMeasurePreserving S ν ν :=
    hT.of_comp_ae_eq e.measurePreserving.quasiMeasurePreserving
      e.measurePreserving_invFun.quasiMeasurePreserving e.right_inv_ae he
  obtain ⟨X₁, hX₁m, hX₁0, hX₁T, hX₁⟩ := hT.exists_measurableSet_mapsTo_of_ae
    (p := fun x ↦ e.invFun (e.toFun x) = x ∧ e.toFun (T x) = S (e.toFun x))
    (by filter_upwards [e.left_inv_ae, he] with x h₁ h₂ using ⟨h₁, h₂⟩)
  have hY : ∀ᵐ y ∂ν, e.toFun (e.invFun y) = y ∧ e.invFun y ∈ X₁ := by
    filter_upwards [e.right_inv_ae,
      e.measurePreserving_invFun.quasiMeasurePreserving.ae (mem_ae_iff.mpr hX₁0)] with y h₁ h₂
      using ⟨h₁, h₂⟩
  obtain ⟨Y₀, hY₀m, hY₀0, hY₀S, hY₀⟩ := hS.exists_measurableSet_mapsTo_of_ae hY
  obtain ⟨X₀, hX₀₁, hX₀m, hX₀0, hX₀T, hf, hg, hinv⟩ :=
    e.measurePreserving.quasiMeasurePreserving.exists_measurableSet_invOn (φ := fun _ : Unit ↦ T)
      (ψ := fun _ ↦ S) e.measurable_toFun hX₁m hX₁0 (fun _ ↦ hX₁T) (fun x hx ↦ (hX₁ x hx).1)
      (fun _ x hx ↦ (hX₁ x hx).2) hY₀m hY₀0 (fun _ ↦ hY₀S) (fun y hy ↦ (hY₀ y hy).1)
      (fun y hy ↦ (hY₀ y hy).2)
  exact ⟨
    { toFun := e.toFun
      invFun := e.invFun
      source := X₀
      target := Y₀
      measurableSet_source := hX₀m
      measurableSet_target := hY₀m
      measure_compl_source := hX₀0
      measure_compl_target := hY₀0
      mapsTo_source := hX₀T ()
      mapsTo_target := hY₀S
      mapsTo_toFun := hf
      mapsTo_invFun := hg
      invFun_toFun := fun _ hx ↦ hinv.1 hx
      toFun_invFun := fun _ hy ↦ hinv.2 hy
      measurePreserving_toFun := e.measurePreserving
      measurePreserving_invFun := e.measurePreserving_invFun
      toFun_comp := fun x hx ↦ (hX₁ x (hX₀₁ hx)).2 }, rfl, rfl⟩

/-- For a quasi-measure-preserving system `T`, isomorphism mod 0 is the existence of a
measure-preserving isomorphism modulo null sets that conjugates `T` to `S` almost everywhere. -/
theorem isIsomorphicModNull_iff_exists_ae (hT : QuasiMeasurePreserving T μ μ) :
    IsIsomorphicModNull T μ S ν ↔
      ∃ e : Mod0MeasureIso X Y μ ν, e.toFun ∘ T =ᵐ[μ] S ∘ e.toFun := by
  refine ⟨fun h ↦ (isIsomorphicModNull_iff_nonempty.mp h).elim fun e ↦
    ⟨e.toMod0MeasureIso, by
      simpa only [IsomorphismModNull.toMod0MeasureIso_toFun] using e.isFactorMap.comp_ae_eq⟩,
    fun ⟨e, he⟩ ↦ ?_⟩
  obtain ⟨e', -, -⟩ := exists_isomorphismModNull_of_ae hT e he
  exact e'.isIsomorphicModNull

namespace IsIsomorphicModNull

/-- Every system is isomorphic mod 0 to itself. -/
protected theorem refl (T : X → X) (μ : Measure X) : IsIsomorphicModNull T μ T μ :=
  (IsomorphismModNull.refl T μ).isIsomorphicModNull

/-- Isomorphism mod 0 is symmetric. -/
protected theorem symm (h : IsIsomorphicModNull T μ S ν) : IsIsomorphicModNull S ν T μ :=
  (isIsomorphicModNull_iff_nonempty.mp h).map IsomorphismModNull.symm

/-- Isomorphism mod 0 is transitive. -/
protected theorem trans (h : IsIsomorphicModNull T μ S ν) (h' : IsIsomorphicModNull S ν R ρ) :
    IsIsomorphicModNull T μ R ρ :=
  (isIsomorphicModNull_iff_nonempty.mp h).elim fun e ↦
    (isIsomorphicModNull_iff_nonempty.mp h').elim fun f ↦ (e.trans f).isIsomorphicModNull

/-- Systems that are conjugate by a measure-preserving measurable equivalence are isomorphic
mod 0. -/
theorem of_measurableEquiv (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (h : Semiconj e T S) :
    IsIsomorphicModNull T μ S ν :=
  (IsomorphismModNull.ofMeasurableEquiv e he h).isIsomorphicModNull

/-- Pre-ergodicity is invariant under isomorphism mod 0. -/
theorem preErgodic_iff (h : IsIsomorphicModNull T μ S ν) : PreErgodic T μ ↔ PreErgodic S ν :=
  (isIsomorphicModNull_iff_nonempty.mp h).elim fun e ↦
    ⟨e.isFactorMap.preErgodic, e.isFactorMap_invFun.preErgodic⟩

/-- Ergodicity is invariant under isomorphism mod 0 of systems given by measurable maps. -/
theorem ergodic_iff (h : IsIsomorphicModNull T μ S ν) (hT : Measurable T) (hS : Measurable S) :
    Ergodic T μ ↔ Ergodic S ν :=
  (isIsomorphicModNull_iff_nonempty.mp h).elim fun e ↦
    ⟨fun h ↦ e.isFactorMap.ergodic h hS, fun h ↦ e.isFactorMap_invFun.ergodic h hT⟩

end IsIsomorphicModNull

/-- The left inverse of a measure-preserving measurable embedding is also a right inverse almost
everywhere. -/
theorem _root_.MeasurableEmbedding.comp_invFun_ae_eq_id_of_measurePreserving [Nonempty X]
    {i : X → Y} (hi : MeasurableEmbedding i) (h : MeasurePreserving i μ ν) :
    i ∘ hi.invFun =ᵐ[ν] id := by
  simpa [comp_def] using (hi.mod0MeasureIso h.map_eq).right_inv_ae

/-- A factor map `i` that is a measurable embedding has its left inverse as a factor map in the
opposite direction. -/
theorem IsFactorMap.isFactorMap_invFun_of_measurableEmbedding [Nonempty X] {i : X → Y}
    (h : IsFactorMap i T S μ ν) (hi : MeasurableEmbedding i) :
    IsFactorMap hi.invFun S T ν μ := by
  have hmp : MeasurePreserving hi.invFun ν μ := by
    simpa using (hi.mod0MeasureIso h.measurePreserving.map_eq).measurePreserving_invFun
  refine ⟨hmp, ?_⟩
  filter_upwards [hi.comp_invFun_ae_eq_id_of_measurePreserving h.measurePreserving,
    hmp.quasiMeasurePreserving.ae h.comp_ae_eq] with y hy hy'
  rw [comp_apply, id] at hy
  rw [comp_apply, comp_apply, hy] at hy'
  rw [comp_apply, comp_apply, ← hy', hi.leftInverse_invFun]

section Restrict

variable {s : Set X}

/-- On a measurable set of full measure, the left inverse of the inclusion is the forward map of a
mod-0 isomorphism onto the set with the pulled-back measure. -/
private theorem exists_mod0MeasureIso_toFun_eq_invFun_subtypeVal [Nonempty s]
    (hs : MeasurableSet s) (hae : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ e : Mod0MeasureIso X s μ (μ.comap Subtype.val),
      e.toFun = (MeasurableEmbedding.subtypeVal hs).invFun :=
  ⟨((MeasurableEmbedding.subtypeVal hs).mod0MeasureIso
      (Measure.map_comap_subtype_coe_eq_self μ hs (ae_iff.mp hae))).symm,
    by rw [Mod0MeasureIso.symm_toFun, MeasurableEmbedding.mod0MeasureIso_invFun]⟩

/-- On an invariant measurable set of full measure, the left inverse of the inclusion is a factor
map from the system onto its restriction, with the pulled-back measure. -/
theorem isFactorMap_invFun_restrict_of_ae_mem [Nonempty s] (hs : MeasurableSet s)
    (hae : ∀ᵐ x ∂μ, x ∈ s) (hMaps : MapsTo T s s) :
    IsFactorMap (MeasurableEmbedding.subtypeVal hs).invFun T (hMaps.restrict T s s) μ
      (μ.comap Subtype.val) := by
  let hf := MeasurableEmbedding.subtypeVal hs
  obtain ⟨e, he⟩ := exists_mod0MeasureIso_toFun_eq_invFun_subtypeVal hs hae
  refine ⟨he ▸ e.measurePreserving, ?_⟩
  have key (y : X) (hy : y ∈ s) : hf.invFun y = ⟨y, hy⟩ := hf.leftInverse_invFun ⟨y, hy⟩
  filter_upwards [hae] with x hx
  rw [comp_apply, comp_apply, key x hx, key (T x) (hMaps hx)]
  exact Subtype.ext (hMaps.val_restrict_apply ⟨x, hx⟩).symm

/-- Restriction to an invariant measurable set of full measure preserves the pulled-back
measure. -/
theorem measurePreserving_restrict_of_ae_mem [NeZero μ] (hT : MeasurePreserving T μ μ)
    (hs : MeasurableSet s) (hae : ∀ᵐ x ∂μ, x ∈ s) (hMaps : MapsTo T s s) :
    MeasurePreserving (hMaps.restrict T s s) (μ.comap Subtype.val) (μ.comap Subtype.val) :=
  have : Nonempty s := Set.Nonempty.to_subtype hae.exists
  (isFactorMap_invFun_restrict_of_ae_mem hs hae hMaps).measurePreserving_target hT
    (hT.measurable.comp measurable_subtypeVal).subtype_mk

/-- A system is isomorphic mod 0 to its restriction to an invariant nonempty measurable set of
full measure, with the pulled-back measure. -/
theorem isIsomorphicModNull_restrict_of_ae_mem [Nonempty s]
    (hs : MeasurableSet s) (hae : ∀ᵐ x ∂μ, x ∈ s) (hMaps : MapsTo T s s) :
    IsIsomorphicModNull T μ (hMaps.restrict T s s) (μ.comap Subtype.val) := by
  have : Nonempty X := Nonempty.map Subtype.val ‹Nonempty s›
  have hcoe : ⇑(MeasurableEquiv.Set.univ s) = Subtype.val := by
    rw [← MeasurableEquiv.coe_toEquiv]
    exact Equiv.Set.coe_univ s
  have hmp : MeasurePreserving (MeasurableEquiv.Set.univ s)
      ((μ.comap Subtype.val).comap Subtype.val) (μ.comap Subtype.val) := by
    rw [hcoe]
    simpa only [Measure.restrict_univ] using
      measurePreserving_subtypeVal (μa := μ.comap Subtype.val) MeasurableSet.univ
  have hconj : Semiconj (MeasurableEquiv.Set.univ s)
      ((mapsTo_univ (hMaps.restrict T s s) univ).restrict (hMaps.restrict T s s) univ univ)
      (hMaps.restrict T s s) := fun x ↦ by
    rw [hcoe]
    exact (mapsTo_univ (hMaps.restrict T s s) univ).val_restrict_apply x
  exact (IsomorphismModNull.ofMeasurableEquivRestrict MeasurableSet.univ hs (by simp)
    (ae_iff.mp hae) (mapsTo_univ _ _) hMaps (MeasurableEquiv.Set.univ s) hmp
    hconj).symm.isIsomorphicModNull

/-- The restriction of a measure-preserving automorphism to an invariant measurable set preserves
the pulled-back measure. The set need not have full measure. -/
theorem measurePreserving_restrictInvariant {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ)
    (hs : MeasurableSet s) (hes : e ⁻¹' s = s) :
    MeasurePreserving (e.restrictInvariant hes) (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  refine MeasurePreserving.of_comp_eq_comp (F := e) measurable_subtypeVal (.subtypeVal hs) ?_
    (funext fun x ↦ e.coe_restrictInvariant_apply hes x)
  rw [(MeasurableEmbedding.subtypeVal hs).map_comap, Subtype.range_coe]
  simpa only [hes] using he.restrict_preimage hs

/-- The inclusion of an invariant measurable set of full measure is a factor map from the
restriction of an automorphism onto the automorphism. -/
theorem isFactorMap_subtypeVal_restrictInvariant (e : X ≃ᵐ X) (hs : MeasurableSet s)
    (hae : ∀ᵐ x ∂μ, x ∈ s) (hes : e ⁻¹' s = s) :
    IsFactorMap Subtype.val (e.restrictInvariant hes) e (μ.comap Subtype.val) μ :=
  .of_semiconj ⟨measurable_subtypeVal,
    Measure.map_comap_subtype_coe_eq_self μ hs (ae_iff.mp hae)⟩ (e.coe_restrictInvariant_apply hes)

/-- The restriction of an automorphism to an invariant measurable set of full measure is ergodic if
and only if the automorphism is. -/
theorem ergodic_restrictInvariant_iff (e : X ≃ᵐ X) (hs : MeasurableSet s)
    (hae : ∀ᵐ x ∂μ, x ∈ s) (hes : e ⁻¹' s = s) :
    Ergodic (e.restrictInvariant hes) (μ.comap Subtype.val) ↔ Ergodic e μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · rw [Measure.comap_zero]
    exact iff_of_true ⟨⟨(e.restrictInvariant hes).measurable, Measure.map_zero _⟩, ⟨by simp⟩⟩
      ⟨⟨e.measurable, Measure.map_zero _⟩, ⟨by simp⟩⟩
  have : Nonempty s := Set.Nonempty.to_subtype hae.exists
  have hMaps : MapsTo e s s := fun _ hx ↦ (Set.ext_iff.1 hes _).2 hx
  have hE : ⇑(e.restrictInvariant hes) = hMaps.restrict e _ _ :=
    funext fun x ↦ Subtype.ext ((e.coe_restrictInvariant_apply hes x).trans
      (hMaps.val_restrict_apply x).symm)
  rw [hE]
  exact ((isIsomorphicModNull_restrict_of_ae_mem hs hae hMaps).ergodic_iff e.measurable
    (hE ▸ (e.restrictInvariant hes).measurable)).symm

end Restrict

section Check

/-- The swap of two points of equal mass is ergodic. -/
theorem ergodic_not_count : Ergodic not (Measure.count : Measure Bool) := by
  have hmp : MeasurePreserving not (Measure.count : Measure Bool) Measure.count := by
    refine ⟨measurable_from_top, Measure.ext_iff_singleton.mpr fun b ↦ ?_⟩
    rw [Measure.map_apply measurable_from_top (measurableSet_singleton b),
      show not ⁻¹' {b} = {!b} by ext c; cases b <;> cases c <;> simp]
    simp
  refine ⟨hmp, ⟨fun s _ hs ↦ ?_⟩⟩
  -- `hs` is an almost-everywhere statement, which for `count` holds at every point: `s` contains
  -- `!b` exactly when it contains `b`.
  have hswap : ∀ b, (!b) ∈ s ↔ b ∈ s := Measure.ae_count_iff.mp hs
  have hconst : ∀ b, b ∈ s ↔ true ∈ s := fun b ↦ by
    cases b
    exacts [hswap true, Iff.rfl]
  have hs₀ : s = univ ∨ s = ∅ := by
    by_cases htrue : true ∈ s
    · exact .inl (eq_univ_of_forall fun b ↦ (hconst b).mpr htrue)
    · exact .inr (eq_empty_of_forall_notMem fun b hb ↦ htrue ((hconst b).mp hb))
  rcases hs₀ with rfl | rfl <;> exact Filter.EventuallyConst.const _

/-- The identity of two points of equal mass is not ergodic. -/
theorem not_ergodic_id_count : ¬ Ergodic id (Measure.count : Measure Bool) := by
  intro h
  rcases h.measure_self_or_compl_eq_zero (s := {true}) (measurableSet_singleton _).nullMeasurableSet
    (by simp) with h₁ | h₁
  · simp at h₁
  · rw [show ({true} : Set Bool)ᶜ = {false} by ext b; cases b <;> simp] at h₁
    simp at h₁

/-- On two points of equal mass, the identity and the swap both preserve the measure but are not
isomorphic mod 0: the swap is ergodic and the identity is not. -/
theorem not_isIsomorphicModNull_id_not :
    ¬ IsIsomorphicModNull id (Measure.count : Measure Bool) not Measure.count := fun h ↦
  not_ergodic_id_count ((h.ergodic_iff measurable_id measurable_from_top).mpr ergodic_not_count)

end Check

end TauCeti
