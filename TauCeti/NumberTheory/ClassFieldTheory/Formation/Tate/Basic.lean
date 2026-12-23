/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Restriction
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality

/-!
# Range comparisons for finite-layer Tate cohomology

For a restriction of finite normal layers `K/E` inside `K/F`, the Galois group of `K/E` is
identified with the image of its inclusion into the Galois group of `K/F`. This file transports
Tate cohomology of the smaller layer along that identification, both with formation coefficients
(`LayerRestriction.tateRangeIso`) and with trivial integral coefficients
(`LayerRestriction.trivialTateRangeIso`). These comparisons are shared by Tate restriction and
Tate corestriction between finite layers.

For a subgroup `H` of the Galois group of a finite normal layer `L`, the layer `L.subgroupLayer H`
of `H` has Galois group `H` and the coefficient module of `L`; its Tate cohomology is Tate
cohomology of `H` with coefficients in the restricted module (`NormalLayer.subgroupLayerTateIso`).
The analogous comparison in ordinary group cohomology (`NormalLayer.subgroupLayerHIso`) identifies
restriction between layers with restriction to the subgroup.

## Main definitions

* `TauCeti.ClassFieldTheory.LayerRestriction.tateRangeIso`: Tate cohomology of the smaller layer
  as Tate cohomology of the image subgroup.
* `TauCeti.ClassFieldTheory.LayerRestriction.trivialTateRangeIso`: the same comparison with
  trivial integral coefficients.
* `TauCeti.ClassFieldTheory.NormalLayer.subgroupLayerTateIso`: Tate cohomology of the layer of a
  subgroup, as Tate cohomology of that subgroup.
* `TauCeti.ClassFieldTheory.NormalLayer.subgroupLayerHIso`: the corresponding comparison for
  ordinary group cohomology.

## Main results

* `TauCeti.ClassFieldTheory.LayerRestriction.tateRangeIso_hom` and
  `TauCeti.ClassFieldTheory.LayerRestriction.trivialTateRangeIso_hom`: each range comparison is
  the Tate map of its compatible pair, in every degree.
* `TauCeti.ClassFieldTheory.NormalLayer.subgroupLayerTateIso_hom`: the subgroup-layer comparison
  is the Tate map of its compatible pair `isIntertwiningMap_repIso_subgroupLayer`.
* `TauCeti.ClassFieldTheory.NormalLayer.cohomologyRes_comp_subgroupLayerHIso_hom`: layer
  restriction agrees with ordinary group-cohomology restriction under the comparison.
* `TauCeti.ClassFieldTheory.LayerRestriction.tateRangeIso_inv_H0π`: in degree zero, the inverse
  comparison sends the class of an invariant element to the class of the same element.
* `TauCeti.ClassFieldTheory.LayerRestriction.tateRangeIso_inv_HNegOneπ`: in degree minus one, the
  inverse comparison sends the class of a norm-zero element to the class of its image under the
  inverse coefficient identification.
-/

public noncomputable section

open CategoryTheory Rep Representation

namespace TauCeti.ClassFieldTheory.LayerRestriction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {small big : NormalLayer G}

/-- The range of the inclusion between finite layer Galois groups is finite. -/
noncomputable local instance instFintypeRange (T : LayerRestriction small big) :
    Fintype T.galHom.range :=
  Fintype.ofFinite _

/-- The identification of coefficient modules intertwines the Galois action of the smaller layer
with the action of the image of its Galois group in the larger one. This is the compatible pair
along which `tateRangeIso` transports Tate cohomology. -/
theorem isIntertwiningMap_repIso_range (T : LayerRestriction small big) (F : Formation G) :
    (small.rep F).ρ.IsIntertwiningMap
      ((Rep.res T.galHom.range.subtype (big.rep F)).ρ.comp
        (MonoidHom.ofInjective T.galHom_injective : small.Gal ≃* T.galHom.range))
      (Representation.equivOfIso (T.repIso F)).toLinearEquiv := by
  refine ⟨fun g x ↦ ?_⟩
  exact Rep.hom_comm_apply (T.repIso F).hom g x

/-- Tate cohomology of the smaller layer, identified with Tate cohomology of the image of its
Galois group in the larger one. The coefficient identification is `repIso`. -/
def tateRangeIso (T : LayerRestriction small big) (F : Formation G) (r : ℤ) :
    small.TateH F r ≅
      tateCohomology (Rep.res T.galHom.range.subtype (big.rep F)) r :=
  TateCohomology.mapIso (M := small.rep F) (N := Rep.res T.galHom.range.subtype (big.rep F))
    (MonoidHom.ofInjective T.galHom_injective)
    (Representation.equivOfIso (T.repIso F)).toLinearEquiv
    (fun γ ↦ LinearMap.ext ((isIntertwiningMap_repIso_range T F).isIntertwining γ)) r

/-- The range comparison is the Tate map attached to the compatible pair
`isIntertwiningMap_repIso_range`. -/
theorem tateRangeIso_hom (T : LayerRestriction small big) (F : Formation G) (r : ℤ) :
    (T.tateRangeIso F r).hom =
      TateCohomology.map _ (T.isIntertwiningMap_repIso_range F).toRes r :=
  TauCeti.TateCohomology.mapIso_hom_eq_map_toRes (T.isIntertwiningMap_repIso_range F) r

/-- In degree zero, the inverse range comparison sends the class of an invariant of the image
subgroup to the class of the same element, read through `repIso`, in the smaller layer. -/
theorem tateRangeIso_inv_H0π (T : LayerRestriction small big) (F : Formation G)
    (x : (Rep.res T.galHom.range.subtype (big.rep F)).ρ.invariants) :
    (T.tateRangeIso F 0).inv (TauCeti.TateCohomology.H0π _ x) =
      TauCeti.TateCohomology.H0π (small.rep F)
        ⟨(T.repIso F).inv.hom x, fun g ↦ by
          rw [← Rep.hom_comm_apply]
          exact congrArg (T.repIso F).inv.hom (x.property ⟨T.galHom g, g, rfl⟩)⟩ := by
  rw [tateRangeIso,
    TauCeti.TateCohomology.mapIso_inv_eq_map_toRes (T.isIntertwiningMap_repIso_range F),
    TauCeti.TateCohomology.H0π_comp_map_apply]
  congr 1
  ext
  rw [TauCeti.TateCohomology.mapInvariants_apply_coe]
  simp

-- The left-hand side is stated through `dsimp% only`: `simp` reduces the carrier of the source
-- `ModuleCat.of ℤ (ker _)` of `HNegOneπ`, and the `abbrev`s `Rep.res`, `NormalLayer.rep` and
-- `Formation.toRep` inside it, before it looks a term up, so the plain form is never found. This
-- follows #8315; see the implementation notes of `Formation/Basic.lean`.
/-- In degree minus one, the inverse range comparison sends the class of a norm-zero element of
the image subgroup to the class of its image under the inverse coefficient identification. -/
@[simp]
theorem tateRangeIso_inv_HNegOneπ (T : LayerRestriction small big) (F : Formation G)
    (x : LinearMap.ker (Rep.res T.galHom.range.subtype (big.rep F)).ρ.norm) :
    (dsimp% only ((T.tateRangeIso F (-1)).inv (TauCeti.TateCohomology.HNegOneπ _ x))) =
      TauCeti.TateCohomology.HNegOneπ (small.rep F) (TauCeti.TateCohomology.mapKerNorm
        (Representation.IsIntertwiningMap.symm (T.isIntertwiningMap_repIso_range F)).toRes x) := by
  rw [tateRangeIso,
    TauCeti.TateCohomology.mapIso_inv_eq_map_toRes (T.isIntertwiningMap_repIso_range F),
    TauCeti.TateCohomology.HNegOneπ_comp_map_apply]

/-! ### Trivial coefficients -/

/-- The identity on `ℤ` intertwines the trivial action of the smaller Galois group with the
trivial action of the image of its Galois group in the larger one. This is the compatible pair
along which `trivialTateRangeIso` transports Tate cohomology. -/
theorem isIntertwiningMap_trivial_range (T : LayerRestriction small big) :
    (Rep.trivial ℤ small.Gal ℤ).ρ.IsIntertwiningMap
      ((Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ)).ρ.comp
        (MonoidHom.ofInjective T.galHom_injective))
      (LinearEquiv.refl ℤ ℤ) :=
  ⟨fun _ _ ↦ rfl⟩

/-- Tate cohomology with trivial integral coefficients on the smaller Galois group, identified
with the restriction of the trivial representation on the larger Galois group to the image of
the inclusion. -/
def trivialTateRangeIso (T : LayerRestriction small big) (r : ℤ) :
    small.TrivialTateH r ≅
      tateCohomology (Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ)) r :=
  TateCohomology.mapIso
    (M := Rep.trivial ℤ small.Gal ℤ)
    (N := Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ))
    (MonoidHom.ofInjective T.galHom_injective)
    (LinearEquiv.refl ℤ ℤ)
    (fun γ ↦ LinearMap.ext ((isIntertwiningMap_trivial_range T).isIntertwining γ)) r

/-- The trivial-coefficient range comparison is the Tate map attached to the compatible pair
`isIntertwiningMap_trivial_range`. -/
theorem trivialTateRangeIso_hom (T : LayerRestriction small big) (r : ℤ) :
    (T.trivialTateRangeIso r).hom =
      TateCohomology.map _ T.isIntertwiningMap_trivial_range.toRes r :=
  TauCeti.TateCohomology.mapIso_hom_eq_map_toRes T.isIntertwiningMap_trivial_range r

-- Stated through `dsimp% only`: the carriers of the trivial representations here are indexed
-- unreduced, as `Rep.V` of a `Rep` structure literal, while `simp` reduces them to `ℤ` before it
-- looks a term up, so the plain form is never found (the convention of #8315).
/-- In degree zero, the trivial-coefficient range comparison preserves the integral invariant
representing a Tate class. -/
@[simp]
theorem trivialTateRangeIso_hom_H0π (T : LayerRestriction small big)
    (x : (Rep.trivial ℤ small.Gal ℤ).ρ.invariants) :
    (dsimp% only ((T.trivialTateRangeIso 0).hom (TauCeti.TateCohomology.H0π _ x))) =
      TauCeti.TateCohomology.H0π
        (Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ))
        ⟨(x : ℤ), fun _ ↦ rfl⟩ := by
  rw [trivialTateRangeIso_hom, TauCeti.TateCohomology.H0π_comp_map_apply]
  congr 1
  ext
  exact (TauCeti.TateCohomology.mapInvariants_apply_coe _ _ _).trans <|
    LinearMap.congr_fun (Representation.IsIntertwiningMap.toRes_hom_toLinearMap _) _

/-- In positive degrees, the trivial-coefficient range comparison agrees with the ordinary
group-cohomology change-of-group isomorphism. -/
@[simp, reassoc]
theorem trivialTateRangeIso_hom_comp_isoGroupCohomology_hom
    (T : LayerRestriction small big) (n : ℕ) [NeZero n] :
    (T.trivialTateRangeIso n).hom ≫
        (TateCohomology.isoGroupCohomology n).hom.app
          (Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ)) =
      (TateCohomology.isoGroupCohomology n).hom.app (Rep.trivial ℤ small.Gal ℤ) ≫
        (groupCohomology.mapIso
          (B := Rep.trivial ℤ small.Gal ℤ)
          (A := Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ))
          (MonoidHom.ofInjective T.galHom_injective) (LinearEquiv.refl ℤ ℤ)
          (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n).hom := by
  rw [trivialTateRangeIso_hom, TauCeti.TateCohomology.map_comp_isoGroupCohomology_hom _
    (Representation.IsIntertwiningMap.ofRes T.isIntertwiningMap_trivial_range) (by simp),
    groupCohomology.mapIso_hom]
  congr 1
  apply groupCohomology.map_congr rfl _ n
  ext
  simp [Representation.IsIntertwiningMap.ofRes_hom_toLinearMap]

/-- The identity on `ℤ` as an equivariant map from the smaller Galois group's trivial
representation to the range-comparison representation. -/
def trivialRangeRepHom (T : LayerRestriction small big) :
    Rep.trivial ℤ small.Gal ℤ ⟶
      Rep.res (MonoidHom.ofInjective T.galHom_injective)
        (Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ)) :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ by ext; rfl⟩

-- Stated through `dsimp% only` (#8315), for the reason given at `trivialTateRangeIso_hom_H0π`.
/-- The trivial range comparison fixes each integer coefficient. -/
@[simp]
theorem trivialRangeRepHom_apply (T : LayerRestriction small big) (x : ℤ) :
    (dsimp% only (T.trivialRangeRepHom x)) = x :=
  (rfl)

/-- The coefficient map in the trivial range comparison is the identity linear map. -/
theorem trivialRangeRepHom_hom_toLinearMap (T : LayerRestriction small big) :
    T.trivialRangeRepHom.hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- Below degree minus one, the trivial-coefficient range comparison agrees with the
group-homology change-of-group isomorphism. -/
@[simp, reassoc]
theorem trivialTateRangeIso_hom_comp_isoGroupHomology_hom
    (T : LayerRestriction small big) (n : ℕ) :
    (T.trivialTateRangeIso (Int.negSucc (n + 1))).hom ≫
        (TateCohomology.isoGroupHomology (Int.negSucc (n + 1)) (n + 1)
          (by rw [Int.negSucc_eq])).hom.app
          (Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ)) =
      (TateCohomology.isoGroupHomology (Int.negSucc (n + 1)) (n + 1)
          (by rw [Int.negSucc_eq])).hom.app (Rep.trivial ℤ small.Gal ℤ) ≫
        groupHomology.map (MonoidHom.ofInjective T.galHom_injective)
          T.trivialRangeRepHom (n + 1) := by
  rw [trivialTateRangeIso_hom, TauCeti.TateCohomology.map_comp_isoGroupHomology_hom]
  congr 1
  apply groupHomology.map_congr rfl _ (n + 1)
  ext
  simp [Representation.IsIntertwiningMap.toRes_hom_toLinearMap, trivialRangeRepHom]

/-- In degree `-2`, the trivial-coefficient range comparison agrees with change of group on first
homology. -/
@[simp, reassoc, elementwise]
theorem trivialTateRangeIso_hom_comp_isoGroupHomology_hom_neg_two
    (T : LayerRestriction small big) :
    (T.trivialTateRangeIso (-2)).hom ≫
        (TateCohomology.isoGroupHomology (-2) 1 rfl).hom.app
          (Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ)) =
      (TateCohomology.isoGroupHomology (-2) 1 rfl).hom.app
          (Rep.trivial ℤ small.Gal ℤ) ≫
        groupHomology.map (MonoidHom.ofInjective T.galHom_injective)
          T.trivialRangeRepHom 1 :=
  T.trivialTateRangeIso_hom_comp_isoGroupHomology_hom 0

/-- Tensoring with the coefficient map for the trivial range comparison is right tensoring by
the induced map on abelianizations. -/
theorem tensorProduct_map_trivialRangeRepHom (T : LayerRestriction small big) :
    TensorProduct.map
        (AddMonoidHom.toIntLinearMap
          (Group.Abelianization.map
            (MonoidHom.ofInjective T.galHom_injective :
              small.Gal →* T.galHom.range)).toAdditive)
        T.trivialRangeRepHom.hom.toLinearMap =
      LinearMap.rTensor ℤ (AddMonoidHom.toIntLinearMap
        (Group.Abelianization.map
          (MonoidHom.ofInjective T.galHom_injective :
            small.Gal →* T.galHom.range)).toAdditive) := by
  rw [T.trivialRangeRepHom_hom_toLinearMap, LinearMap.rTensor_def]

/-- In degree `-2`, the trivial range comparison becomes the map induced on abelianizations
under the generic low-degree identifications. -/
@[simp]
theorem HNegTwoAddEquivAbelianization_trivialTateRangeIso_hom_neg_two
    (T : LayerRestriction small big) (x : small.TrivialTateH (-2)) :
    TensorProduct.rid ℤ (Additive (Group.Abelianization T.galHom.range))
        (TauCeti.TateCohomology.HNegTwoAddEquivTensorOfIsTrivial
          (Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ))
          ((T.trivialTateRangeIso (-2)).hom x)) =
      (Group.Abelianization.map (MonoidHom.ofInjective T.galHom_injective)).toAdditive
        (TauCeti.TateCohomology.HNegTwoAddEquivAbelianization x) := by
  rw [TauCeti.TateCohomology.HNegTwoAddEquivTensorOfIsTrivial_apply,
    T.trivialTateRangeIso_hom_comp_isoGroupHomology_hom_neg_two_apply]
  let y : groupHomology.H1 (Rep.trivial ℤ small.Gal ℤ) :=
    (TateCohomology.isoGroupHomology (-2) 1 rfl).hom.app
      (Rep.trivial ℤ small.Gal ℤ) x
  -- The homology functor's object and `groupHomology.H1` are definitionally equal aliases, so
  -- the bundled composition must be realigned before its naturality theorem can rewrite.
  change TensorProduct.rid ℤ (Additive (Group.Abelianization T.galHom.range))
    (groupHomology.H1AddEquivOfIsTrivial _
      (groupHomology.map _ T.trivialRangeRepHom 1 y)) = _
  rw [TauCeti.groupHomology.H1AddEquivOfIsTrivial_map,
    TauCeti.TateCohomology.HNegTwoAddEquivAbelianization_apply,
    TauCeti.TateCohomology.HNegTwoAddEquivTensorOfIsTrivial_apply]
  -- Realign the coercions inserted by the generic homology naturality theorem with the concrete
  -- integral linear maps used by the tensor comparison lemma.
  change TensorProduct.rid ℤ (Additive (Group.Abelianization T.galHom.range))
      (TensorProduct.map
        (AddMonoidHom.toIntLinearMap
          (Group.Abelianization.map (MonoidHom.ofInjective T.galHom_injective :
            small.Gal →* T.galHom.range)).toAdditive)
        T.trivialRangeRepHom.hom.toLinearMap
        (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ small.Gal ℤ) y)) =
    (Group.Abelianization.map (MonoidHom.ofInjective T.galHom_injective)).toAdditive
      (TensorProduct.rid ℤ (Additive (Group.Abelianization small.Gal))
        (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ small.Gal ℤ) y))
  rw [T.tensorProduct_map_trivialRangeRepHom, LinearMap.rid_rTensor_apply,
    AddMonoidHom.coe_toIntLinearMap]

end TauCeti.ClassFieldTheory.LayerRestriction

namespace TauCeti.ClassFieldTheory.NormalLayer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (L : NormalLayer G) (F : Formation G) (H : Subgroup L.Gal)

/-- The identification of the coefficient module of the layer of `H` with the coefficient module
of `L` intertwines the action of the Galois group of the layer of `H` with the action of `H` on
the restricted module. This is the compatible pair along which `subgroupLayerTateIso` transports
Tate cohomology. -/
theorem isIntertwiningMap_repIso_subgroupLayer :
    ((L.subgroupLayer H).rep F).ρ.IsIntertwiningMap
      ((Rep.res H.subtype (L.rep F)).ρ.comp
        (L.subgroupGalEquiv H : (L.subgroupLayer H).Gal →* H))
      (Representation.equivOfIso ((L.subgroupRestriction H).repIso F)).toLinearEquiv := by
  -- The action of `H` on the restricted module, read through `subgroupGalEquiv`, is the action
  -- along `galHom`, since `galHom` is the inclusion of `H` after `subgroupGalEquiv`.
  have hσ : (Rep.res H.subtype (L.rep F)).ρ.comp
        (L.subgroupGalEquiv H : (L.subgroupLayer H).Gal →* H) =
      (Rep.res (L.subgroupRestriction H).galHom (L.rep F)).ρ := by
    rw [galHom_subgroupRestriction]
    exact MonoidHom.comp_assoc _ _ _
  rw [hσ]
  exact Rep.isIntertwiningMap_hom_res ((L.subgroupRestriction H).repIso F).hom

/-- Ordinary cohomology of the layer of `H` is the group cohomology of `H` with coefficients in
the restricted coefficient module of `L`. -/
def subgroupLayerHIso (n : ℕ) :
    (L.subgroupLayer H).H F n ≅ groupCohomology (Rep.res H.subtype (L.rep F)) n :=
  groupCohomology.mapIso (L.subgroupGalEquiv H)
    (Representation.equivOfIso ((L.subgroupRestriction H).repIso F)).toLinearEquiv
    (fun γ ↦ LinearMap.ext ((L.isIntertwiningMap_repIso_subgroupLayer F H).isIntertwining γ)) n

/-- Layer restriction, followed by the subgroup-layer comparison, is the ordinary restriction of
group cohomology along the subgroup inclusion. -/
@[reassoc]
theorem cohomologyRes_comp_subgroupLayerHIso_hom (n : ℕ) :
    (L.subgroupRestriction H).cohomologyRes F n ≫ (L.subgroupLayerHIso F H n).hom =
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype (L.rep F))) n := by
  rw [LayerRestriction.cohomologyRes_def, subgroupLayerHIso, groupCohomology.mapIso_hom,
    ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · rw [L.galHom_subgroupRestriction]
    ext γ
    simp
  · ext x
    simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, Rep.resMap_hom_toLinearMap,
      Rep.hom_ofHom, Representation.IntertwiningMap.toLinearMap_apply,
      Representation.Equiv.coe_toIntertwiningMap,
      Rep.hom_id, Representation.IntertwiningMap.id_apply]
    exact congrArg Subtype.val (((L.subgroupRestriction H).repIso F).inv_hom_id_apply x)

variable [Fintype H]

/-- **Tate cohomology of the layer of `H` is Tate cohomology of `H`** with coefficients in the
restriction of the coefficient module of `L`. -/
def subgroupLayerTateIso (r : ℤ) :
    (L.subgroupLayer H).TateH F r ≅ tateCohomology (Rep.res H.subtype (L.rep F)) r :=
  TateCohomology.mapIso (L.subgroupGalEquiv H)
    (Representation.equivOfIso ((L.subgroupRestriction H).repIso F)).toLinearEquiv
    (fun γ ↦ LinearMap.ext ((L.isIntertwiningMap_repIso_subgroupLayer F H).isIntertwining γ)) r

/-- The comparison `subgroupLayerTateIso` is the Tate map attached to the compatible pair
`isIntertwiningMap_repIso_subgroupLayer`. -/
@[simp]
theorem subgroupLayerTateIso_hom (r : ℤ) :
    (L.subgroupLayerTateIso F H r).hom =
      TateCohomology.map _ (L.isIntertwiningMap_repIso_subgroupLayer F H).toRes r :=
  TauCeti.TateCohomology.mapIso_hom_eq_map_toRes (L.isIntertwiningMap_repIso_subgroupLayer F H) r

end TauCeti.ClassFieldTheory.NormalLayer
