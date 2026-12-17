/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence

/-!
# Equipments under equivalence

This module characterizes when `PseudoDoubleCategory.srcTgt D` is an isofibration, transfers
companions, conjoints, and the equipment property across equivalences in `DblCat`, and proves
Shulman's criterion characterizing equivalences of equipments via equivalences on tight categories
and globular hom-categories:

* `TauCeti.isIsofibration_srcTgt_iff_nonempty_companion_iso`: `srcTgt D` is an isofibration iff
  every tight isomorphism in `D` admits a companion.
* `CategoryTheory.Bicategory.Equivalence.liftCompanion`,
  `CategoryTheory.Bicategory.Equivalence.liftConjoint`,
  `CategoryTheory.Bicategory.Equivalence.isEquipment_of_unit`,
  `CategoryTheory.Bicategory.Equivalence.isEquipment_of_companion_iso`,
  `CategoryTheory.Bicategory.Equivalence.isEquipment_of_isIsofibration`, and
  `CategoryTheory.Bicategory.Equivalence.isEquipment_iff_of_isIsofibration`: transfer of
  companions, conjoints, and `IsEquipment` across equivalences in `DblCat`.
* `CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor`,
  `TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`, and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff`: a pseudo double functor `F : D ⟶ E` with
  `[IsEquipment D]` and `[(srcTgt E).IsIsofibration]` (in particular, between equipments) is part
  of an equivalence in `DblCat` (resp. `EquipCat`) iff `F.toFunctor` and every
  `F.toPrelaxDoubleFunctor.mapHomFunctor a b` are equivalences.

The proofs reuse the bridge between `TauCeti.DblCat.CompatibleEquivalences` and
`CategoryTheory.Functor.CompatibleEquivalence` together with the fiberwise equivalence criterion of
`TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic`.

## References

* A. Grothendieck and M. Raynaud, *SGA 1* (Exposé VI).
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §7 (Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-- `srcTgt D : LooseArrow D ⥤ D × D` is an isofibration iff every tight isomorphism in `D`
admits a companion. -/
theorem isIsofibration_srcTgt_iff_nonempty_companion_iso (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    (srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom) := by
  rw [Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso]
  constructor
  · intro h a b i
    obtain ⟨⟨a', b', m⟩, ⟨f', g', α⟩, hφ⟩ := h ⟨b, b, looseId b⟩ (a, b) (Iso.prod i (Iso.refl b))
    have : (srcTgt D).IsStronglyCartesian (Iso.prod i (Iso.refl b)).hom
        (⟨f', g', α⟩ : (⟨a', b', m⟩ : LooseArrow D) ⟶ ⟨b, b, looseId b⟩) := hφ
    have hdom := Prod.mk.inj (IsHomLift.domain_eq (srcTgt D) (Iso.prod i (Iso.refl b)).hom
      (⟨f', g', α⟩ : (⟨a', b', m⟩ : LooseArrow D) ⟶ ⟨b, b, looseId b⟩))
    obtain ⟨ha, hb⟩ := hdom
    dsimp only at ha hb
    subst a' b'
    obtain ⟨rfl, rfl⟩ := by
      have hl := hφ.toIsHomLift
      rw [Iso.prod_hom] at hl
      exact (LooseArrow.isHomLift_srcTgt_iff i.hom (𝟙 b)
        (⟨f', g', α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨b, b, looseId b⟩)).mp hl
    have : IsCartesianCell α := (isCartesianCell_iff_isStronglyCartesian α).mpr hφ
    exact ⟨Companion.ofRestriction (Restriction.ofIsCartesianCell α)⟩
  · intro h Y R e
    rcases Y with ⟨c, d, n⟩
    rcases R with ⟨a, b⟩
    let i : a ≅ c := (CategoryTheory.Prod.fst D D).mapIso e
    let j : b ≅ d := (CategoryTheory.Prod.snd D D).mapIso e
    obtain ⟨Ci⟩ := h i
    obtain ⟨Cj'⟩ := h j.symm
    let Gj : Conjoint j.hom := Cj'.toConjointInv j.symm
    let Rst := Restriction.ofCompanionConjoint Ci n Gj
    exact ⟨⟨a, b, Rst.loose⟩, ⟨i.hom, j.hom, Rst.cell⟩,
      IsCartesianCell.isStronglyCartesian Rst.cell⟩

end TauCeti

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti
open scoped PseudoDoubleCategoryStruct

variable {D E : DblCat.{u, v, w, x}}

private theorem tight_unit_conj (e : Bicategory.Equivalence D E) {a b : D} (f : a ⟶ b) :
    e.toTight.unit.app a ≫ e.inv.map (e.hom.map f) ≫ e.toTight.unitInv.app b = f := by
  have h : e.toTight.unit.app a ≫ e.toTight.inverse.map (e.toTight.functor.map f) ≫
      e.toTight.unitInv.app b = f := by
    have h1 := (e.toTight.unit.naturality f).symm
    dsimp only [Functor.id_map, Functor.comp_map] at h1
    rw [← Category.assoc, h1, Category.assoc]
    dsimp only [CategoryTheory.Equivalence.unit, CategoryTheory.Equivalence.unitInv]
    rw [Iso.hom_inv_id_app, Category.comp_id]
  exact h

/-- Construct a companion of `f : a ⟶ b` in `D` from companions of the tight unit components at
`a` and `b` and a companion of `e.hom.map f` in `E`. -/
noncomputable def liftCompanion (e : Bicategory.Equivalence D E) {a b : D} {f : a ⟶ b}
    (ha : Companion (e.toTight.unit.app a)) (hf : Companion (e.hom.map f))
    (hb : Companion (e.toTight.unitInv.app b)) : Companion f :=
  (ha.comp ((e.inv.mapCompanion hf).comp hb)).cast (e.tight_unit_conj f)

@[simp]
theorem liftCompanion_loose (e : Bicategory.Equivalence D E) {a b : D} {f : a ⟶ b}
    (ha : Companion (e.toTight.unit.app a)) (hf : Companion (e.hom.map f))
    (hb : Companion (e.toTight.unitInv.app b)) :
    (e.liftCompanion ha hf hb).loose = ha.loose ⊙ (e.inv.mapLoose hf.loose ⊙ hb.loose) :=
  (rfl)

/-- Construct a conjoint of `f : a ⟶ b` in `D` from conjoints of the tight unit components at
`a` and `b` and a conjoint of `e.hom.map f` in `E`. -/
noncomputable def liftConjoint (e : Bicategory.Equivalence D E) {a b : D} {f : a ⟶ b}
    (ha : Conjoint (e.toTight.unit.app a)) (hf : Conjoint (e.hom.map f))
    (hb : Conjoint (e.toTight.unitInv.app b)) : Conjoint f :=
  (ha.comp ((e.inv.mapConjoint hf).comp hb)).cast (e.tight_unit_conj f)

@[simp]
theorem liftConjoint_loose (e : Bicategory.Equivalence D E) {a b : D} {f : a ⟶ b}
    (ha : Conjoint (e.toTight.unit.app a)) (hf : Conjoint (e.hom.map f))
    (hb : Conjoint (e.toTight.unitInv.app b)) :
    (e.liftConjoint ha hf hb).loose = (hb.loose ⊙ e.inv.mapLoose hf.loose) ⊙ ha.loose :=
  (rfl)

/-- Transfer `HasCompanions` from `E` to `D` along an equivalence `D ≌ E` when the tight unit and
inverse-unit components in `D` have companions. -/
theorem hasCompanions_of_unit (e : Bicategory.Equivalence D E) [HasCompanions E]
    (hunit : ∀ a : D, Nonempty (Companion (e.toTight.unit.app a)))
    (hunitInv : ∀ a : D, Nonempty (Companion (e.toTight.unitInv.app a))) :
    HasCompanions D where
  nonempty_companion {a b} f := by
    obtain ⟨ha⟩ := hunit a
    obtain ⟨hb⟩ := hunitInv b
    exact ⟨e.liftCompanion ha (Companion.choose (e.hom.map f)) hb⟩

/-- Transfer `HasConjoints` from `E` to `D` along an equivalence `D ≌ E` when the tight unit and
inverse-unit components in `D` have conjoints. -/
theorem hasConjoints_of_unit (e : Bicategory.Equivalence D E) [HasConjoints E]
    (hunit : ∀ a : D, Nonempty (Conjoint (e.toTight.unit.app a)))
    (hunitInv : ∀ a : D, Nonempty (Conjoint (e.toTight.unitInv.app a))) :
    HasConjoints D where
  nonempty_conjoint {a b} f := by
    obtain ⟨ha⟩ := hunit a
    obtain ⟨hb⟩ := hunitInv b
    exact ⟨e.liftConjoint ha (Conjoint.choose (e.hom.map f)) hb⟩

/-- Transfer `IsEquipment` from `E` to `D` along an equivalence `D ≌ E` when the tight unit and
inverse-unit components in `D` have companions. -/
theorem isEquipment_of_unit (e : Bicategory.Equivalence D E) [IsEquipment E]
    (hunit : ∀ a : D, Nonempty (Companion (e.toTight.unit.app a)))
    (hunitInv : ∀ a : D, Nonempty (Companion (e.toTight.unitInv.app a))) :
    IsEquipment D := by
  have : HasCompanions D := e.hasCompanions_of_unit hunit hunitInv
  have : HasConjoints D := e.hasConjoints_of_unit
    (fun a => let ⟨C⟩ := hunitInv a; ⟨C.toConjointInv (e.toTight.unitIso.app a).symm⟩)
    (fun a => let ⟨C⟩ := hunit a; ⟨C.toConjointInv (e.toTight.unitIso.app a)⟩)
  exact {}

/-- Transfer `IsEquipment` from `E` to `D` along an equivalence `D ≌ E` when every tight
isomorphism in `D` has a companion. -/
theorem isEquipment_of_companion_iso (e : Bicategory.Equivalence D E) [IsEquipment E]
    (hiso : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D :=
  e.isEquipment_of_unit
    (fun a => hiso (e.toTight.unitIso.app a))
    (fun a => hiso (e.toTight.unitIso.app a).symm)

/-- Transfer `IsEquipment` from `E` to `D` along an equivalence `D ≌ E` when `srcTgt D` is an
isofibration. -/
theorem isEquipment_of_isIsofibration (e : Bicategory.Equivalence D E) [IsEquipment E]
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration] : IsEquipment D :=
  e.isEquipment_of_companion_iso
    ((isIsofibration_srcTgt_iff_nonempty_companion_iso D).mp inferInstance)

/-- Across an equivalence in `DblCat` between pseudo double categories whose source–target functors
are isofibrations, `D` is an equipment iff `E` is an equipment. -/
theorem isEquipment_iff_of_isIsofibration (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] :
    IsEquipment D ↔ IsEquipment E :=
  ⟨fun _ => e.symm.isEquipment_of_isIsofibration, fun _ => e.isEquipment_of_isIsofibration⟩

private theorem isEquivalence_mapSquare_congr {C₁ C₂ D₁ D₂ : Type*}
    [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
    {p : C₁ ⥤ C₂} {q : D₁ ⥤ D₂} {F₁ F₂ : C₁ ⥤ D₁} {G₁ G₂ : C₂ ⥤ D₂}
    (hF : F₁ = F₂) (hG : G₁ = G₂) {w₁ : F₁ ⋙ q = p ⋙ G₁} {w₂ : F₂ ⋙ q = p ⋙ G₂} {S : C₂}
    (h : (Functor.Fiber.mapSquare w₁ S).IsEquivalence) :
    (Functor.Fiber.mapSquare w₂ S).IsEquivalence := by
  subst hF hG
  exact h

/-- Every equivalence `D ≌ E` in `DblCat` with `srcTgt D` an isofibration induces an equivalence on
every globular hom-category. -/
theorem isEquivalence_mapHomFunctor (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  refine (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_mapHomFunctor a b).mp ?_
  let C := e.toCompatibleEquivalences
  have hG : (C.tight.prod C.tight).functor = e.hom.toFunctor.prod e.hom.toFunctor := by
    rw [CategoryTheory.Equivalence.prod_functor, C.tight_functor]
  exact isEquivalence_mapSquare_congr C.looseArrow_functor hG
    (C.toFiberCompatibleEquivalence.isEquivalence_mapSquare (a, b))

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti.DblCat

open CategoryTheory

/-- A pseudo double functor `F : D ⟶ E` with `D` an equipment and `srcTgt E` an isofibration
(in particular, between equipments) is the forward part of an equivalence in `DblCat` iff `F` is an
equivalence on tight categories and on every globular hom-category (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment {D E : DblCat.{u, v, w, x}} [IsEquipment D]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] (F : D ⟶ E) :
    (∃ e : CategoryTheory.Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor, fun a b => e.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨hF, hhom⟩
    let e₀ : CategoryTheory.Equivalence D E := F.toFunctor.asEquivalence
    have hcart : ∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
        [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
        (PseudoDoubleCategory.srcTgt E).IsCartesian ((e₀.prod e₀).functor.map u)
          (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
      intro R S X Y u φ hφ
      have hsc : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ := inferInstance
      subst_hom_lift (PseudoDoubleCategory.srcTgt D) u φ
      rcases X with ⟨a, b, m⟩
      rcases Y with ⟨c, d, n⟩
      rcases φ with ⟨f, g, α⟩
      have : IsCartesianCell α := (isCartesianCell_iff_isStronglyCartesian α).mpr hsc
      have : IsCartesianCell (F.mapCell α) :=
        F.toLax.isCartesianCell_mapCell_of_companion_of_conjoint
          (Companion.choose f) (Conjoint.choose g)
          (F.mapCompanion (Companion.choose f)) (F.mapConjoint (Conjoint.choose g)) α
      have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
          ((e₀.prod e₀).functor.map ((PseudoDoubleCategory.srcTgt D).map ⟨f, g, α⟩))
          (F.toPrelaxDoubleFunctor.mapLooseArrow.map ⟨f, g, α⟩) :=
        IsCartesianCell.isStronglyCartesian (F.mapCell α)
      exact inferInstance
    have hfib : ∀ S : D × D, (Functor.Fiber.mapSquare
        F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt S).IsEquivalence :=
      fun ⟨a, b⟩ =>
        (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_mapHomFunctor a b).mpr (hhom a b)
    let efib := Functor.CompatibleEquivalence.ofMapSquare (e₀ := e₀.prod e₀)
      F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hcart hfib
    let C := efib.toDblCatCompatibleEquivalences rfl
      (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)
    exact ⟨C.toEquivalence, C.toEquivalence_hom⟩

end TauCeti.DblCat

namespace TauCeti.EquipCat

open CategoryTheory

/-- Equivalences between `D` and `E` in `EquipCat` correspond bijectively to equivalences between
their underlying pseudo double categories in `DblCat`, preserving `hom` and `inv`. -/
def equivalenceEquivDblCat (D E : EquipCat.{u, v, w, x}) :
    CategoryTheory.Bicategory.Equivalence D E ≃
      CategoryTheory.Bicategory.Equivalence D.toDblCat E.toDblCat where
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
theorem equivalenceEquivDblCat_hom {D E : EquipCat.{u, v, w, x}}
    (e : CategoryTheory.Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_inv {D E : EquipCat.{u, v, w, x}}
    (e : CategoryTheory.Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_hom {D E : EquipCat.{u, v, w, x}}
    (e : CategoryTheory.Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom :=
  (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_inv {D E : EquipCat.{u, v, w, x}}
    (e : CategoryTheory.Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv :=
  (rfl)

/-- A pseudo double functor `F : D ⟶ E` between equipments is the forward part of an equivalence
in `EquipCat` iff `F` is an equivalence on tight categories and on every globular hom-category
(Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : CategoryTheory.Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  rw [← DblCat.exists_equivalence_hom_eq_iff_of_isEquipment (D := D.toDblCat) (E := E.toDblCat) F]
  exact ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
    fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩

end TauCeti.EquipCat
