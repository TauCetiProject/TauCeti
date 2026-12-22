/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Terminal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Strict
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Instances

/-!
# An equivalence that does not preserve the equipment property

`NonEquipment.TwoObjects` has two objects and exactly one tight arrow between each pair.
Its only loose arrows are identities, and every admissible boundary has a unique cell.
The double category is strict.
Collapsing both objects to the terminal double category is an equivalence in `DblCat`.
Nevertheless the tight isomorphism between the two distinct objects has no companion or
conjoint, so `TwoObjects` is not an equipment.

This example explains the hypothesis about companions of tight isomorphisms in transport
of the equipment property along an equivalence: an equivalence need not supply loose arrows
between distinct, isomorphic objects.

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

end TauCeti.NonEquipment
