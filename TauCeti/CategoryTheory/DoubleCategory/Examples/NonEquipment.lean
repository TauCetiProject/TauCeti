/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Equivalence
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Terminal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Strict
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Instances

/-!
# Counterexamples for equivalences of non-equipments

This module constructs two sharpness counterexamples for equivalences of pseudo double categories
when the equipment / isofibration assumption is omitted (Shulman [Sh, §7, Theorem 7.8 and
Corollary 7.9]):

1. `NonEquipment.TwoObjects` has two objects and a unique tight arrow between each pair, with only
   identity loose arrows and singleton cells. Collapsing both objects to the terminal double
   category `Discrete PUnit` is an equivalence in `DblCat`, yet `TwoObjects` is not an equipment
   (nor is `srcTgt TwoObjects` an isofibration), and the equivalence fails to induce an equivalence
   on the empty hom-category `LooseHom left right`.
2. `NonEquipment.ExtraLoose` modifies `TwoObjects` by adding one non-identity loose arrow on `right`
   with no cells to or from the identity loose arrow. The inclusion `ExtraLoose.fromTerminal` of
   the terminal double category at `left` is an equivalence on tight categories and on every
   globular hom-category `LooseHom a b`, yet does not extend to an equivalence in `DblCat`
   because `ExtraLoose` is not an equipment (`srcTgt ExtraLoose` is not an isofibration).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, §7, especially Theorem 7.8 and Corollary 7.9.
-/

public section

namespace TauCeti.NonEquipment

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-- Two objects with a unique tight arrow between every pair, carrying only identity loose
arrows. The type alias separates this double category from other structures on `Codiscrete`. -/
-- Exposed to reuse the codiscrete category and its object constructors.
@[expose]
def TwoObjects := Codiscrete Bool

instance : Category TwoObjects := Codiscrete.instCategory Bool

instance (a b : TwoObjects) : Unique (a ⟶ b) :=
  Codiscrete.uniqueHom a b

/-- One of the two distinct objects of the example. -/
def left : TwoObjects := Codiscrete.mk false

/-- The other object of the example. -/
def right : TwoObjects := Codiscrete.mk true

theorem left_ne_right : left ≠ right := by
  intro h
  have := congrArg Codiscrete.as h
  cases this

/-- Loose arrows are lifted equalities of objects; all framed cells are singletons. -/
instance : PseudoDoubleCategoryStruct TwoObjects where
  Loose a b := PLift (a = b)
  Cell _ _ _ _ := PUnit
  looseId _ := ⟨rfl⟩
  looseComp m n := ⟨m.down.trans n.down⟩
  cellId _ := PUnit.unit
  vcomp _ _ _ _ := PUnit.unit
  unitCell _ := PUnit.unit
  hcomp _ _ := PUnit.unit
  leftUnitor _ := PUnit.unit
  leftUnitorInv _ := PUnit.unit
  rightUnitor _ := PUnit.unit
  rightUnitorInv _ := PUnit.unit
  associator _ _ _ := PUnit.unit
  associatorInv _ _ _ := PUnit.unit

/-- The pseudo double category with only identity loose arrows and singleton cells. -/
instance : PseudoDoubleCategory TwoObjects where
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := rfl
  unitCell_id _ := rfl
  unitCell_comp _ _ _ := rfl
  hcomp_cellId _ _ := rfl
  interchange _ _ _ _ _ _ _ := rfl
  leftUnitor_vcomp_inv _ := rfl
  leftUnitorInv_vcomp _ := rfl
  rightUnitor_vcomp_inv _ := rfl
  rightUnitorInv_vcomp _ := rfl
  associator_vcomp_inv _ _ _ := rfl
  associatorInv_vcomp _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  associator_naturality _ _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance (a b : TwoObjects) : Subsingleton (Loose a b) :=
  inferInstanceAs (Subsingleton (PLift (a = b)))

instance {a b c d : TwoObjects} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Unique (Cell m n f g) :=
  inferInstanceAs (Unique PUnit)

/-- Loose composition is strictly associative and unital, with identity coherence cells. -/
instance : PseudoDoubleCategory.Strict TwoObjects where
  looseId_looseComp _ := Subsingleton.elim _ _
  looseComp_looseId _ := Subsingleton.elim _ _
  looseComp_assoc _ _ _ := Subsingleton.elim _ _
  leftUnitor_eqToHom _ := Subsingleton.elim _ _
  rightUnitor_eqToHom _ := Subsingleton.elim _ _
  associator_eqToHom _ _ _ := Subsingleton.elim _ _

/-- There is a loose arrow precisely when its endpoints are equal. -/
@[simp]
theorem nonempty_loose_iff (a b : TwoObjects) : Nonempty (Loose a b) ↔ a = b :=
  ⟨fun ⟨m⟩ ↦ m.down, fun h ↦ ⟨⟨h⟩⟩⟩

/-- The unique tight isomorphism between the two distinct objects. -/
def crossing : left ≅ right := Codiscrete.iso left right

/-- The crossing tight isomorphism has no companion, since there is no loose arrow with
its endpoints. -/
theorem isEmpty_companion_crossing : IsEmpty (Companion crossing.hom) :=
  ⟨fun F ↦ left_ne_right F.loose.down⟩

/-- The crossing tight isomorphism has no conjoint either. -/
theorem isEmpty_conjoint_crossing : IsEmpty (Conjoint crossing.hom) :=
  ⟨fun F ↦ left_ne_right F.loose.down.symm⟩

/-- Having only identity loose arrows prevents this double category from being an equipment. -/
theorem not_isEquipment : ¬ IsEquipment TwoObjects := by
  intro h
  obtain ⟨F⟩ := HasCompanions.nonempty_companion crossing.hom
  exact isEmpty_companion_crossing.false F

/-- Choose the left object to obtain a pseudo double functor from the terminal double category.
Together with collapse to the terminal category, this gives the equivalence below. -/
def fromTerminal : PseudoDoubleFunctor (Discrete PUnit) TwoObjects where
  toFunctor := Functor.fromPUnit left
  mapLoose _ := ⟨rfl⟩
  mapCell _ := PUnit.unit
  mapCell_id _ := rfl
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := rfl
  mapComp_naturality _ _ := rfl
  mapComp_assoc _ _ _ := rfl
  mapUnit_left _ := rfl
  mapUnit_right _ := rfl

@[simp]
theorem fromTerminal_toFunctor : fromTerminal.toFunctor = Functor.fromPUnit left := (rfl)

private def unitHom : PseudoDoubleFunctor.id TwoObjects ⟶
    (StrictPseudoDoubleFunctor.toTerminal TwoObjects).toPseudoDoubleFunctor.comp fromTerminal where
  app _ := default
  naturality _ _ _ := Subsingleton.elim _ _
  appLoose _ := PUnit.unit
  naturality_cell _ := rfl
  mapUnit_compat _ := rfl
  mapComp_compat _ _ := rfl

private def unitInv :
    (StrictPseudoDoubleFunctor.toTerminal TwoObjects).toPseudoDoubleFunctor.comp fromTerminal ⟶
      PseudoDoubleFunctor.id TwoObjects where
  app _ := default
  naturality _ _ _ := Subsingleton.elim _ _
  appLoose _ := PUnit.unit
  naturality_cell _ := rfl
  mapUnit_compat _ := rfl
  mapComp_compat _ _ := rfl

/-- The collapse to the terminal double category is an equivalence, even though the source
has no loose arrows between its distinct objects. -/
def terminalEquivalence :
    Bicategory.Equivalence (DblCat.of TwoObjects) DblCat.terminal where
  hom := (StrictPseudoDoubleFunctor.toTerminal TwoObjects).toPseudoDoubleFunctor
  inv := fromTerminal
  unit :=
    { hom := unitHom
      inv := unitInv
      -- Supply the singleton instances explicitly across the bundled DblCat endpoints.
      hom_inv_id := LaxTightTrans.ext (fun _ ↦ @Subsingleton.elim Unit _ _ _)
        (fun _ ↦ @Subsingleton.elim PUnit _ _ _)
      inv_hom_id := LaxTightTrans.ext (fun _ ↦ @Subsingleton.elim Unit _ _ _)
        (fun _ ↦ @Subsingleton.elim PUnit _ _ _) }
  counit := eqToIso (@Subsingleton.elim
    (PseudoDoubleFunctor (Discrete PUnit) (Discrete PUnit)) _ _ _)
  left_triangle := by
    apply Iso.ext
    refine LaxTightTrans.ext (fun a ↦ ?_) (fun m ↦ ?_)
    -- The terminal tight category is discrete; its cell types are PUnit.
    · exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
    · exact @Subsingleton.elim PUnit _ _ _

@[simp]
theorem terminalEquivalence_hom : terminalEquivalence.hom =
    (StrictPseudoDoubleFunctor.toTerminal TwoObjects).toPseudoDoubleFunctor := (rfl)

@[simp]
theorem terminalEquivalence_inv : terminalEquivalence.inv = fromTerminal := (rfl)

/-- An equipment and a non-equipment can be equivalent in the bicategory of pseudo double
categories. -/
theorem exists_equivalence_not_isEquipment :
    ∃ D E : DblCat.{0, 0, 0, 0},
      Nonempty (Bicategory.Equivalence D E) ∧ ¬ IsEquipment D ∧ IsEquipment E :=
  ⟨DblCat.of TwoObjects, DblCat.terminal, ⟨terminalEquivalence⟩, not_isEquipment,
    isEquipment_discretePUnit⟩

/-- The source–target functor of `TwoObjects` is not an isofibration, since `crossing` has no
companion. -/
theorem not_isIsofibration_srcTgt :
    ¬ (PseudoDoubleCategory.srcTgt TwoObjects).IsIsofibration := by
  rw [isIsofibration_srcTgt_iff_nonempty_companion_iso]
  intro h
  obtain ⟨F⟩ := h crossing
  exact isEmpty_companion_crossing.false F

/-- Without the equipment / isofibration hypothesis on the source, an equivalence in `DblCat`
need not induce equivalences on all globular hom-categories (`LooseHom left right` is empty). -/
theorem not_isEquivalence_toTerminal_mapHomFunctor :
    ¬ ((StrictPseudoDoubleFunctor.toTerminal.{0, 0, 0, 0, 0, 0, 0} TwoObjects).toPseudoDoubleFunctor
        |>.toPrelaxDoubleFunctor.mapHomFunctor left right).IsEquivalence := by
  intro h
  let F :=
    (StrictPseudoDoubleFunctor.toTerminal.{0, 0, 0, 0, 0, 0, 0} TwoObjects).toPseudoDoubleFunctor
      |>.toPrelaxDoubleFunctor.mapHomFunctor left right
  let _ : F.IsEquivalence := h
  let x : Loose.{0, 0, 0, 0} left right := F.objPreimage PUnit.unit
  exact left_ne_right x.down

/-- Forward failure of Shulman's Corollary 7.9 without the equipment assumption: there is an
equivalence in `DblCat` whose forward functor fails to be an equivalence on a globular
hom-category. -/
theorem exists_equivalence_not_isEquivalence_mapHomFunctor :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (e : Bicategory.Equivalence D E) (a b : D),
      ¬ (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨DblCat.of TwoObjects, DblCat.terminal, terminalEquivalence, left, right,
    not_isEquivalence_toTerminal_mapHomFunctor⟩

/-! ### Second counterexample: tight and hom-wise equivalence that is not a double equivalence -/

/-- Two objects with a unique tight arrow between every pair, carrying identity loose arrows
plus one extra non-identity loose arrow on `ExtraLoose.right`. -/
-- Exposed to reuse the codiscrete category and its object constructors.
@[expose]
def ExtraLoose := Codiscrete Bool

namespace ExtraLoose

instance : Category ExtraLoose := Codiscrete.instCategory Bool

instance (a b : ExtraLoose) : Unique (a ⟶ b) :=
  Codiscrete.uniqueHom a b

/-- One of the two distinct objects of `ExtraLoose`. -/
def left : ExtraLoose := Codiscrete.mk false

/-- The other object of `ExtraLoose`, which carries an extra non-identity loose arrow. -/
def right : ExtraLoose := Codiscrete.mk true

theorem left_ne_right : left ≠ right := by
  intro h
  have := congrArg Codiscrete.as h
  cases this

/-- Loose arrows exist only between equal objects; `right` carries an additional `true` loose
arrow, and cells witness equality of the Boolean tags. -/
instance : PseudoDoubleCategoryStruct ExtraLoose where
  Loose a b := { p : Bool // a = b ∧ (p = true → a = right) }
  Cell m n _ _ := PLift (m.val = n.val)
  looseId a := ⟨false, rfl, by simp⟩
  looseComp m n := ⟨m.val || n.val, m.property.1.trans n.property.1, fun h => by
    rcases Bool.or_eq_true_iff.mp h with hm | hn
    · exact m.property.2 hm
    · exact m.property.1.trans (n.property.2 hn)⟩
  cellId _ := ⟨rfl⟩
  vcomp α β _ _ := ⟨α.down.trans β.down⟩
  unitCell _ := ⟨rfl⟩
  hcomp α β := ⟨congrArg₂ (· || ·) α.down β.down⟩
  leftUnitor _ := ⟨Bool.false_or _⟩
  leftUnitorInv _ := ⟨(Bool.false_or _).symm⟩
  rightUnitor _ := ⟨Bool.or_false _⟩
  rightUnitorInv _ := ⟨(Bool.or_false _).symm⟩
  associator _ _ _ := ⟨Bool.or_assoc _ _ _⟩
  associatorInv _ _ _ := ⟨(Bool.or_assoc _ _ _).symm⟩

instance {a b c d : ExtraLoose} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) :
    Subsingleton (Cell m n f g) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- `ExtraLoose` is a pseudo double category. -/
instance : PseudoDoubleCategory ExtraLoose where
  id_vcomp _ := Subsingleton.elim _ _
  vcomp_id _ := Subsingleton.elim _ _
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  unitCell_id _ := Subsingleton.elim _ _
  unitCell_comp _ _ _ := Subsingleton.elim _ _
  hcomp_cellId _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ _ _ _ := Subsingleton.elim _ _
  leftUnitor_vcomp_inv _ := Subsingleton.elim _ _
  leftUnitorInv_vcomp _ := Subsingleton.elim _ _
  rightUnitor_vcomp_inv _ := Subsingleton.elim _ _
  rightUnitorInv_vcomp _ := Subsingleton.elim _ _
  associator_vcomp_inv _ _ _ := Subsingleton.elim _ _
  associatorInv_vcomp _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Include the terminal pseudo double category into `ExtraLoose` at `left`. -/
-- Exposed so `obj`, `mapLoose`, and `mapCell` reduce in the counterexample proofs.
@[expose]
def fromTerminal :
    PseudoDoubleFunctor.{0, 0, 0, 0, 0, 0, 0, 0} (Discrete PUnit.{1}) ExtraLoose where
  toFunctor := Functor.fromPUnit left
  mapLoose _ := looseId left
  mapCell _ := ⟨rfl⟩
  mapCell_id _ := Subsingleton.elim _ _
  mapCell_vcomp _ _ _ _ := Subsingleton.elim _ _
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := Subsingleton.elim _ _
  mapComp_naturality _ _ := Subsingleton.elim _ _
  mapComp_assoc _ _ _ := Subsingleton.elim _ _
  mapUnit_left _ := Subsingleton.elim _ _
  mapUnit_right _ := Subsingleton.elim _ _

@[simp]
theorem fromTerminal_toFunctor : fromTerminal.toFunctor = Functor.fromPUnit left := (rfl)

theorem fromTerminal_obj (a : Discrete PUnit.{1}) : fromTerminal.obj a = left := (rfl)

@[simp]
theorem fromTerminal_mapLoose {a b : Discrete PUnit.{1}} (m : Loose a b) :
    fromTerminal.mapLoose m = looseId left := (rfl)

/-- The tight functor of `ExtraLoose.fromTerminal` is an equivalence of categories. -/
theorem isEquivalence_fromTerminal_toFunctor : fromTerminal.toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk fromTerminal.toFunctor
    ((Functor.const ExtraLoose).obj (⟨()⟩ : Discrete PUnit.{1}))
    (NatIso.ofComponents (fun _ => eqToIso (Subsingleton.elim _ _))
      (fun _ => Subsingleton.elim _ _))
    (NatIso.ofComponents (fun _ => Codiscrete.iso _ _)
      (fun _ => Subsingleton.elim _ _))).isEquivalence_functor

private theorem loose_left_val (m : Loose left left) : m.val = false := by
  by_contra h
  have ht : m.val = true := Bool.eq_true_of_not_eq_false h
  exact left_ne_right (m.property.2 ht)

/-- Every globular hom-category functor induced by `ExtraLoose.fromTerminal` is an
equivalence. -/
theorem isEquivalence_fromTerminal_mapHomFunctor (a b : Discrete PUnit.{1}) :
    (fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  let F := fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b
  let G : LooseHom (fromTerminal.obj a) (fromTerminal.obj b) ⥤ LooseHom a b :=
    { obj _ := PUnit.unit
      map _ := PUnit.unit
      map_id _ := rfl
      map_comp _ _ := rfl }
  let η : 𝟭 (LooseHom a b) ≅ F ⋙ G :=
    NatIso.ofComponents (fun _ =>
      { hom := PUnit.unit
        inv := PUnit.unit
        hom_inv_id := rfl
        inv_hom_id := rfl })
      (fun _ => rfl)
  let ε : G ⋙ F ≅ 𝟭 (LooseHom (fromTerminal.obj a) (fromTerminal.obj b)) :=
    NatIso.ofComponents (fun m =>
      { hom := ⟨(loose_left_val m).symm⟩
        inv := ⟨loose_left_val m⟩
        hom_inv_id := @Subsingleton.elim (Cell _ _ (𝟙 _) (𝟙 _)) inferInstance _ _
        inv_hom_id := @Subsingleton.elim (Cell _ _ (𝟙 _) (𝟙 _)) inferInstance _ _ })
      (fun _ => @Subsingleton.elim (Cell _ _ (𝟙 _) (𝟙 _)) inferInstance _ _)
  exact (CategoryTheory.Equivalence.mk F G η ε).isEquivalence_functor

/-- `ExtraLoose.fromTerminal` does not extend to an equivalence in `DblCat`, since the extra
loose arrow on `right` is not isomorphic to any loose arrow in the essential image of
`fromTerminal.mapLooseArrow`. -/
theorem not_exists_equivalence_fromTerminal :
    ¬ ∃ e : Bicategory.Equivalence DblCat.terminal.{0, 0, 0} (DblCat.of ExtraLoose),
      e.hom = fromTerminal := by
  rintro ⟨e, he⟩
  let Y : LooseArrow ExtraLoose := ⟨right, right, ⟨true, rfl, fun _ => rfl⟩⟩
  let X : LooseArrow (Discrete PUnit.{1}) := e.toLooseArrow.functor.objPreimage Y
  let φ : e.toLooseArrow.functor.obj X ≅ Y := e.toLooseArrow.functor.objObjPreimageIso Y
  have hX : (e.toLooseArrow.functor.obj X).loose.val = false := by
    rw [e.toLooseArrow_functor, he]
    rfl
  have hval : (e.toLooseArrow.functor.obj X).loose.val = Y.loose.val := by
    simpa using φ.hom.cell.down
  rw [hX] at hval
  exact Bool.false_ne_true hval

/-- `ExtraLoose` has no companion for the crossing isomorphism `left ≅ right`. -/
theorem not_isIsofibration_srcTgt : ¬ (PseudoDoubleCategory.srcTgt ExtraLoose).IsIsofibration := by
  rw [isIsofibration_srcTgt_iff_nonempty_companion_iso]
  intro h
  obtain ⟨F⟩ := h (Codiscrete.iso left right)
  exact left_ne_right F.loose.property.1

/-- `ExtraLoose` is not an equipment. -/
theorem not_isEquipment : ¬ IsEquipment ExtraLoose := by
  intro h
  exact not_isIsofibration_srcTgt inferInstance

end ExtraLoose

/-- Converse failure of Shulman's Corollary 7.9 without the equipment assumption: a pseudo double
functor that is an equivalence on tight categories and on every globular hom-category `LooseHom a b`
need not be part of an equivalence in `DblCat`. -/
theorem exists_tight_and_hom_isEquivalence_not_doubleEquivalence :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      F.toFunctor.IsEquivalence ∧
        (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
        ¬ ∃ e : Bicategory.Equivalence D E, e.hom = F :=
  ⟨DblCat.terminal, DblCat.of ExtraLoose, ExtraLoose.fromTerminal,
    ExtraLoose.isEquivalence_fromTerminal_toFunctor,
    ExtraLoose.isEquivalence_fromTerminal_mapHomFunctor,
    ExtraLoose.not_exists_equivalence_fromTerminal⟩

end TauCeti.NonEquipment
