/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Equivalence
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
between distinct, isomorphic objects. It also witnesses the failure of the forward direction
of Shulman's Corollary 7.9 for arbitrary pseudo double categories: the equivalence to the
terminal double category fails to induce an equivalence on `LooseHom left right`.

Conversely, `NonEquipment.TwoObjectsExtra` adds a non-identity loose endomorphism at `true`
to `TwoObjects`, while keeping `fromTerminalExtra : Discrete PUnit ⥤ TwoObjectsExtra` at `false`
an equivalence on tight categories and on every globular hom-category `LooseHom a b`; yet it is
not part of an equivalence in `DblCat`, showing the backward direction of Corollary 7.9 also
requires the equipment hypothesis.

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

/-! ### Sharpness of the hom-category criterion for equivalences -/

/-- The collapse to the terminal double category does not induce an equivalence on
`LooseHom left right`, since `Loose left right` is empty while the target hom-category is
nonempty. -/
theorem not_isEquivalence_toTerminal_mapHomFunctor_left_right :
    ¬ ((terminalEquivalence :
        Bicategory.Equivalence (DblCat.of TwoObjects) DblCat.terminal.{0, 0, 0}).hom
        |>.toPrelaxDoubleFunctor.mapHomFunctor left right).IsEquivalence := by
  intro h
  have := h.essSurj
  let F := (terminalEquivalence :
    Bicategory.Equivalence (DblCat.of TwoObjects) DblCat.terminal.{0, 0, 0}).hom
  let x := (F.toPrelaxDoubleFunctor.mapHomFunctor left right).objPreimage (looseId (F.obj left))
  exact left_ne_right x.down

/-- For arbitrary pseudo double categories, an equivalence in `DblCat` need not induce an
equivalence on every globular hom-category `LooseHom a b`. -/
theorem exists_equivalence_not_isEquivalence_mapHomFunctor :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (e : Bicategory.Equivalence D E) (a b : D),
      ¬ (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨DblCat.of TwoObjects, DblCat.terminal.{0, 0, 0}, terminalEquivalence, left, right,
    not_isEquivalence_toTerminal_mapHomFunctor_left_right⟩

/-- Two objects with a unique tight arrow between every pair, identity loose arrows everywhere,
and one extra loose endomorphism at `true`. -/
-- Exposed to reuse the codiscrete category and its object constructors.
@[expose]
def TwoObjectsExtra := Codiscrete Bool

instance : Category TwoObjectsExtra := Codiscrete.instCategory Bool

instance (a b : TwoObjectsExtra) : Unique (a ⟶ b) :=
  Codiscrete.uniqueHom a b

/-- One of the two distinct objects of `TwoObjectsExtra`. -/
def extraLeft : TwoObjectsExtra := Codiscrete.mk false

/-- The other object of `TwoObjectsExtra`, carrying an extra loose endomorphism. -/
def extraRight : TwoObjectsExtra := Codiscrete.mk true

/-- The two objects of `TwoObjectsExtra` are distinct. -/
theorem extraLeft_ne_extraRight : extraLeft ≠ extraRight := by
  intro h
  have := congrArg Codiscrete.as h
  cases this

/-- Loose arrows are pairs `(a = b)` together with a flag `p : Bool` that may only be `true` at
`extraRight`; cells witness equality of the flags. -/
instance : PseudoDoubleCategoryStruct TwoObjectsExtra where
  Loose a b := { p : Bool // a = b ∧ (p = true → a = extraRight) }
  Cell m n _ _ := PLift (m.val = n.val)
  looseId a := ⟨false, rfl, fun h => Bool.noConfusion h⟩
  looseComp m n :=
    ⟨m.val || n.val, m.property.1.trans n.property.1, fun h => by
      rcases Bool.or_eq_true m.val n.val |>.mp h with hm | hn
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

instance {a b c d : TwoObjectsExtra} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (m.val = n.val)))

instance : PseudoDoubleCategory TwoObjectsExtra where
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

/-- Inclusion of the terminal double category at `extraLeft`. -/
def fromTerminalExtra :
    PseudoDoubleFunctor.{0, 0, 0, 0, 0, 0, 0, 0} (Discrete PUnit.{1}) TwoObjectsExtra where
  toFunctor := Functor.fromPUnit extraLeft
  mapLoose _ := looseId extraLeft
  mapCell _ := ⟨rfl⟩
  mapCell_id _ := rfl
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := Subsingleton.elim _ _
  mapComp_naturality _ _ := Subsingleton.elim _ _
  mapComp_assoc _ _ _ := Subsingleton.elim _ _
  mapUnit_left _ := Subsingleton.elim _ _
  mapUnit_right _ := Subsingleton.elim _ _

@[simp]
theorem fromTerminalExtra_toFunctor :
    fromTerminalExtra.toFunctor = Functor.fromPUnit extraLeft := (rfl)

@[simp]
theorem fromTerminalExtra_mapLoose_val {a b : Discrete PUnit.{1}} (m : Loose a b) :
    (fromTerminalExtra.mapLoose m).val = false := (rfl)

private def fromTerminalExtraTightEquiv :
    Discrete PUnit.{1} ≌ TwoObjectsExtra where
  functor := Functor.fromPUnit extraLeft
  inverse :=
    { obj _ := ⟨PUnit.unit⟩
      map _ := 𝟙 _ }
  unitIso := Discrete.natIso fun ⟨()⟩ => Iso.refl _
  counitIso := Codiscrete.natIso

theorem isEquivalence_fromTerminalExtra_toFunctor :
    fromTerminalExtra.toFunctor.IsEquivalence := by
  rw [fromTerminalExtra_toFunctor]
  exact fromTerminalExtraTightEquiv.isEquivalence_functor

theorem isEquivalence_fromTerminalExtra_mapHomFunctor (a b : Discrete PUnit.{1}) :
    (fromTerminalExtra.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have : Subsingleton (LooseHom a b) :=
    @Unique.instSubsingleton _ (PseudoDoubleCategory.Terminal.uniqueLoose.{0, 0, 0} a b)
  have : ∀ m n : LooseHom a b, Subsingleton (m ⟶ n) := fun m n =>
    @Unique.instSubsingleton _ (PseudoDoubleCategory.Terminal.uniqueCell.{0, 0, 0} m n (𝟙 a) (𝟙 b))
  have : ∀ m n : LooseHom (fromTerminalExtra.obj a) (fromTerminalExtra.obj b),
      Subsingleton (m ⟶ n) := fun m n => inferInstanceAs (Subsingleton (Globular m n))
  have ha : fromTerminalExtra.obj a = extraLeft :=
    Functor.congr_obj fromTerminalExtra_toFunctor a
  let u0 : LooseHom a b := looseId.{0, 0, 0, 0} a
  have hfalse : ∀ m : LooseHom (fromTerminalExtra.obj a) (fromTerminalExtra.obj b),
      m = (fromTerminalExtra.toPrelaxDoubleFunctor.mapHomFunctor a b).obj u0 := by
    intro m
    rcases (m : Loose (fromTerminalExtra.obj a) (fromTerminalExtra.obj b)) with ⟨p, _, hp⟩
    apply Subtype.ext
    cases p
    · simp only [PrelaxDoubleFunctor.mapHomFunctor_obj, fromTerminalExtra_mapLoose_val]
    · exact False.elim (extraLeft_ne_extraRight (ha.symm.trans (hp rfl)))
  let eqv : LooseHom a b ≌ LooseHom (fromTerminalExtra.obj a) (fromTerminalExtra.obj b) :=
    { functor := fromTerminalExtra.toPrelaxDoubleFunctor.mapHomFunctor a b
      inverse :=
        { obj _ := u0
          map _ := ⟨⟩
          map_id _ := rfl
          map_comp _ _ := rfl }
      unitIso := NatIso.ofComponents (fun _ => eqToIso (Subsingleton.elim _ _))
        (fun {_ _} _ => Subsingleton.elim _ _)
      counitIso := NatIso.ofComponents (fun m => eqToIso (hfalse m).symm)
        (fun {_ _} _ => Subsingleton.elim _ _)
      functor_unitIso_comp _ := Subsingleton.elim _ _ }
  exact eqv.isEquivalence_functor

/-- `fromTerminalExtra` is not part of an equivalence in `DblCat`, since the extra loose
endomorphism at `extraRight` is not in the essential image on `LooseArrow`. -/
theorem not_exists_equivalence_fromTerminalExtra :
    ¬ ∃ e : Bicategory.Equivalence DblCat.terminal.{0, 0, 0} (DblCat.of TwoObjectsExtra),
      e.hom = fromTerminalExtra := by
  rintro ⟨e, he⟩
  let Y : LooseArrow TwoObjectsExtra :=
    ⟨extraRight, extraRight, (⟨true, rfl, fun _ => rfl⟩ : Loose extraRight extraRight)⟩
  let X := e.toLooseArrow.functor.objPreimage Y
  let i : e.toLooseArrow.functor.obj X ≅ Y := e.toLooseArrow.functor.objObjPreimageIso Y
  have hsrc : (e.toLooseArrow.functor.obj X).loose.val = false := by
    rw [Bicategory.Equivalence.toLooseArrow_functor, he]
    exact fromTerminalExtra_mapLoose_val X.loose
  have hcell : (e.toLooseArrow.functor.obj X).loose.val = true := by
    simpa [Y] using i.hom.cell.down
  exact Bool.false_ne_true (hsrc.symm.trans hcell)

/-- For arbitrary pseudo double categories, being an equivalence on tight categories and on every
globular hom-category does not imply being part of an equivalence in `DblCat`. -/
theorem exists_isEquivalence_tight_hom_not_equivalence :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      IsEquipment D ∧
      F.toFunctor.IsEquivalence ∧
      (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
      ¬ ∃ e : Bicategory.Equivalence D E, e.hom = F :=
  ⟨DblCat.terminal.{0, 0, 0}, DblCat.of TwoObjectsExtra, fromTerminalExtra,
    isEquipment_discretePUnit, isEquivalence_fromTerminalExtra_toFunctor,
    isEquivalence_fromTerminalExtra_mapHomFunctor, not_exists_equivalence_fromTerminalExtra⟩

end TauCeti.NonEquipment
