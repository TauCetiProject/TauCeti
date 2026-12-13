/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo

/-!
# Equivalences and transport of equipments

This module develops the theory of equivalences of equipments and transport of the equipment
property along equivalences of pseudo double categories:

1. **Transport along retracts and equivalences**: if `D` is a tight retract of an equipment `E`
   through a normal lax double functor `G : LaxDoubleFunctor E D`, and every tight isomorphism in
   `D` has a companion (equivalently `(srcTgt D).IsIsofibration`), then `D` is an equipment
   (`TauCeti.IsEquipment.of_retract_normalLax`,
   `CategoryTheory.Bicategory.Equivalence.isEquipment`,
   `CategoryTheory.Bicategory.Equivalence.isEquipment_of_isIsofibration`, and
   `CategoryTheory.Bicategory.Equivalence.isEquipment_iff`).
2. **Fiberwise equivalence criterion for equipments**: a pseudo double functor `F : D ⟶ E`
   between equipments is part of an equivalence in `DblCat` (equivalently in `EquipCat`) iff its
   tight functor `F.toFunctor` is an equivalence and every hom-category functor
   `F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence
   (`TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`,
   `TauCeti.EquipCat.exists_equivalence_hom_eq_iff`, and `TauCeti.EquipCat.equivalenceEquivDblCat`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7
  (Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9).
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Transport of companions, conjoints, and equipments -/

section Transport

/-- If `D` is a tight retract of `E` via a normal lax double functor `G : LaxDoubleFunctor E D`,
`E` has companions, and every tight isomorphism in `D` has a companion, then `D` has companions. -/
theorem HasCompanions.of_retract_normalLax
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal] (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    [HasCompanions E] (hiso : ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom)) :
    HasCompanions D where
  nonempty_companion {a b} f := by
    obtain ⟨C₁⟩ := hiso (η.app a)
    obtain ⟨C₂⟩ := hiso (η.app b).symm
    let C_GF : Companion (G.map (F.map f)) := G.mapCompanion (Companion.choose (F.map f))
    exact ⟨(C₁.comp (C_GF.comp C₂)).cast (NatIso.naturality_2 η f)⟩

/-- If `D` is a tight retract of `E` via a normal lax double functor `G : LaxDoubleFunctor E D`,
`E` has conjoints, and every tight isomorphism in `D` has a conjoint, then `D` has conjoints. -/
theorem HasConjoints.of_retract_normalLax
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal] (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    [HasConjoints E] (hiso : ∀ {a b : D} (e : a ≅ b), Nonempty (Conjoint e.hom)) :
    HasConjoints D where
  nonempty_conjoint {a b} f := by
    obtain ⟨C₁⟩ := hiso (η.app a)
    obtain ⟨C₂⟩ := hiso (η.app b).symm
    let C_GF : Conjoint (G.map (F.map f)) := G.mapConjoint (Conjoint.choose (F.map f))
    exact ⟨(C₁.comp (C_GF.comp C₂)).cast (NatIso.naturality_2 η f)⟩

/-- If `D` is a tight retract of an equipment `E` via a normal lax double functor `G`, and every
tight isomorphism in `D` has a companion, then `D` is an equipment. -/
theorem IsEquipment.of_retract_normalLax
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F : D ⥤ E) (G : LaxDoubleFunctor E D) [G.IsNormal] (η : 𝟭 D ≅ F ⋙ G.toFunctor)
    [IsEquipment E] (hiso : ∀ {a b : D} (e : a ≅ b), Nonempty (Companion e.hom)) :
    IsEquipment D := by
  have : HasCompanions D := HasCompanions.of_retract_normalLax F G η hiso
  have : HasConjoints D := HasConjoints.of_retract_normalLax F G η fun e =>
    let ⟨C⟩ := hiso e.symm; ⟨C.toConjointInv e.symm⟩
  exact IsEquipment.of_hasCompanions_hasConjoints

end Transport

end TauCeti

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

/-- Transport `HasCompanions` backwards along an equivalence in `DblCat` when every tight
isomorphism in the source has a companion. -/
theorem hasCompanions {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [HasCompanions E] (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    HasCompanions D :=
  HasCompanions.of_retract_normalLax e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- Transport `HasConjoints` backwards along an equivalence in `DblCat` when every tight
isomorphism in the source has a conjoint. -/
theorem hasConjoints {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [HasConjoints E] (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Conjoint i.hom)) :
    HasConjoints D :=
  HasConjoints.of_retract_normalLax e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- Transport `IsEquipment` backwards along an equivalence in `DblCat` when every tight
isomorphism in the source has a companion (Shulman [Sh, §7]). -/
theorem isEquipment {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [IsEquipment E] (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) :
    IsEquipment D :=
  IsEquipment.of_retract_normalLax e.hom.toFunctor e.inv.toLax e.toTight.unitIso hiso

/-- Transport `IsEquipment` backwards along an equivalence in `DblCat` when `srcTgt D` is an
isofibration. -/
theorem isEquipment_of_isIsofibration {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) [IsEquipment E]
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration] : IsEquipment D :=
  e.isEquipment ((isIsofibration_srcTgt_iff_nonempty_companion_iso D).mp inferInstance)

/-- Across an equivalence in `DblCat` between pseudo double categories whose `srcTgt` functors are
isofibrations, one is an equipment iff the other is. -/
theorem isEquipment_iff {D E : DblCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt.{u, v, w, x} E).IsIsofibration] :
    IsEquipment D ↔ IsEquipment E :=
  ⟨fun _ => e.symm.isEquipment_of_isIsofibration, fun _ => e.isEquipment_of_isIsofibration⟩

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

/-! ### Shulman's equivalence criterion -/

namespace DblCat

variable {D E : DblCat.{u, v, w, x}}

/-- Shulman's equivalence criterion for equipments (Shulman [Sh, Corollary 7.9]): a pseudo double
functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat` iff `F.toFunctor` is
an equivalence of categories and every hom-category functor `F.mapHomFunctor a b` is an
equivalence. -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  rw [exists_equivalence_hom_eq_iff_of_isPreFibered F]
  refine ⟨fun ⟨hF, _, hhom⟩ => ⟨hF, hhom⟩, fun ⟨hF, hhom⟩ => ⟨hF, fun u φ _ => ?_, hhom⟩⟩
  have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ :=
    CategoryTheory.Functor.IsFibered.isStronglyCartesian_of_isCartesian
      (PseudoDoubleCategory.srcTgt D) u φ
  have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
    PseudoDoubleFunctor.isStronglyCartesian_mapLooseArrow_map F u φ
  exact CategoryTheory.Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian
    (PseudoDoubleCategory.srcTgt E) _ _

end DblCat

namespace EquipCat

/-- Equivalences in `EquipCat` are canonically in bijection with equivalences between the
underlying pseudo double categories in `DblCat`. -/
-- Exposed so hom and inv compute in the types of the unit and counit projection lemmas.
@[expose]
def equivalenceEquivDblCat (D E : EquipCat.{u, v, w, x}) :
    Bicategory.Equivalence D E ≃ Bicategory.Equivalence D.toDblCat E.toDblCat where
  toFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := e.left_triangle }
  invFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := e.left_triangle }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivalenceEquivDblCat_apply_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) : (equivalenceEquivDblCat D E e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) : (equivalenceEquivDblCat D E e).inv = e.inv :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_unit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) : (equivalenceEquivDblCat D E e).unit = e.unit :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D E) : (equivalenceEquivDblCat D E e).counit = e.counit :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_unit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).unit = e.unit :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_counit {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).counit = e.counit :=
  (rfl)

/-- A pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in `EquipCat`
iff `F.toFunctor` is an equivalence of categories and every hom-category functor
`F.mapHomFunctor a b` is an equivalence (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have h : (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      ∃ e : Bicategory.Equivalence D.toDblCat E.toDblCat, e.hom = F :=
    ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
      fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩
  exact h.trans (DblCat.exists_equivalence_hom_eq_iff_of_isEquipment F)

end EquipCat

end TauCeti
