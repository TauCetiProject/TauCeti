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

This example also shows that the forward direction of the hom-category equivalence
characterization fails without tight-isomorphism companions (`TwoObjects` and the terminal
double category are equivalent in `DblCat`, yet `LooseHom left right` is empty). A second
two-object pseudo double category `NonEquipment.TwoObjectsArrow`, with a loose arrow
`LooseHom arrowLeft arrowRight` and no loose arrow in the opposite direction, admits a pseudo double
functor from the terminal double category that is an equivalence on tight categories and on
every `LooseHom` category without extending to an equivalence in `DblCat`, showing that the
converse also fails without companions for tight isomorphisms.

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

/-- In `terminalEquivalence`, the forward pseudo double functor fails to be an equivalence on
`LooseHom left right`, showing that an equivalence in `DblCat` need not induce equivalences on
hom-categories when tight isomorphisms lack companions. -/
theorem not_isEquivalence_terminalEquivalence_mapHomFunctor :
    ¬ (terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor left right).IsEquivalence := by
  intro _
  let x : LooseHom left right :=
    (terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor left right).objPreimage
      (looseId.{0, 0, 0, 0} (D := Discrete PUnit.{1}) (Discrete.mk PUnit.unit))
  exact left_ne_right x.down

/-! ### Sharpness of the converse hom-category equivalence criterion -/

/-- Two objects with a unique tight arrow between every pair and a single non-identity loose arrow
from `false` to `true`, used to show that tight and hom-category equivalences do not force a
double equivalence without tight-isomorphism companions. -/
@[expose]
def TwoObjectsArrow := Codiscrete Bool

instance : Category TwoObjectsArrow := Codiscrete.instCategory Bool

instance (a b : TwoObjectsArrow) : Unique (a ⟶ b) :=
  Codiscrete.uniqueHom a b

/-- One of the two distinct objects of `TwoObjectsArrow`. -/
def arrowLeft : TwoObjectsArrow := Codiscrete.mk false

/-- The other object of `TwoObjectsArrow`. -/
def arrowRight : TwoObjectsArrow := Codiscrete.mk true

theorem arrowLeft_ne_arrowRight : arrowLeft ≠ arrowRight := by
  intro h
  have := congrArg Codiscrete.as h
  cases this

/-- Loose arrows record the order on `Bool`; cells relate equalities of top and bottom
endpoints. -/
instance : PseudoDoubleCategoryStruct TwoObjectsArrow where
  Loose a b := PLift (a.as ≤ b.as)
  Cell {a b c d} _ _ _ _ := PLift (a = b ↔ c = d)
  looseId _ := ⟨le_rfl⟩
  looseComp m n := ⟨m.down.trans n.down⟩
  cellId _ := ⟨Iff.rfl⟩
  vcomp α β _ _ := ⟨α.down.trans β.down⟩
  unitCell _ := ⟨by simp⟩
  hcomp {a b c a' b' c' m m' n n' _ _ _} α β :=
    ⟨by
      have hL : a = c ↔ a = b ∧ b = c :=
        ⟨fun hac => by
          cases hac
          exact ⟨Codiscrete.ext (le_antisymm m.down m'.down),
            Codiscrete.ext (le_antisymm m'.down m.down)⟩,
          fun ⟨hab, hbc⟩ => hab.trans hbc⟩
      have hR : a' = c' ↔ a' = b' ∧ b' = c' :=
        ⟨fun hac => by
          cases hac
          exact ⟨Codiscrete.ext (le_antisymm n.down n'.down),
            Codiscrete.ext (le_antisymm n'.down n.down)⟩,
          fun ⟨hab, hbc⟩ => hab.trans hbc⟩
      exact hL.trans ((and_congr α.down β.down).trans hR.symm)⟩
  leftUnitor _ := ⟨Iff.rfl⟩
  leftUnitorInv _ := ⟨Iff.rfl⟩
  rightUnitor _ := ⟨Iff.rfl⟩
  rightUnitorInv _ := ⟨Iff.rfl⟩
  associator _ _ _ := ⟨Iff.rfl⟩
  associatorInv _ _ _ := ⟨Iff.rfl⟩

instance (a b : TwoObjectsArrow) : Subsingleton (Loose a b) :=
  inferInstanceAs (Subsingleton (PLift (a.as ≤ b.as)))

instance {a b c d : TwoObjectsArrow} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) : Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (a = b ↔ c = d)))

/-- The pseudo double category on `TwoObjectsArrow`. -/
instance : PseudoDoubleCategory TwoObjectsArrow where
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

/-- Inclusion of the terminal double category at `arrowLeft`. -/
def fromTerminalToArrow :
    PseudoDoubleFunctor.{0, 0, 0, 0, 0, 0, 0, 0} (Discrete PUnit.{1}) TwoObjectsArrow where
  toFunctor := Functor.fromPUnit arrowLeft
  mapLoose _ := ⟨le_rfl⟩
  mapCell _ := ⟨Iff.rfl⟩
  mapCell_id _ := Subsingleton.elim _ _
  mapCell_vcomp _ _ _ _ := Subsingleton.elim _ _
  mapUnit _ := CellIso.refl _
  mapComp _ _ := CellIso.refl _
  mapUnit_naturality _ := Subsingleton.elim _ _
  mapComp_naturality _ _ := Subsingleton.elim _ _
  mapComp_assoc _ _ _ := Subsingleton.elim _ _
  mapUnit_left _ := Subsingleton.elim _ _
  mapUnit_right _ := Subsingleton.elim _ _

/-- `fromTerminalToArrow` is an equivalence on tight categories. -/
theorem isEquivalence_fromTerminalToArrow_toFunctor :
    fromTerminalToArrow.toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk fromTerminalToArrow.toFunctor (Functor.star TwoObjectsArrow)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _)
    (NatIso.ofComponents (fun _ => Codiscrete.iso _ _)
      fun _ => Subsingleton.elim _ _)).isEquivalence_functor

/-- `fromTerminalToArrow` is an equivalence on every globular hom-category. -/
theorem isEquivalence_fromTerminalToArrow_mapHomFunctor (a b : Discrete PUnit.{1}) :
    (fromTerminalToArrow.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  let G : LooseHom (fromTerminalToArrow.obj a) (fromTerminalToArrow.obj b) ⥤ LooseHom a b :=
    { obj := fun _ => looseId.{0, 0, 0, 0} a
      map := fun _ => cellId.{0, 0, 0, 0} (looseId.{0, 0, 0, 0} a)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let _inst (m n : LooseHom (fromTerminalToArrow.obj a) (fromTerminalToArrow.obj b)) :
      Subsingleton (m ⟶ n) :=
    inferInstanceAs (Subsingleton (PLift (arrowLeft = arrowLeft ↔ arrowLeft = arrowLeft)))
  (CategoryTheory.Equivalence.mk (fromTerminalToArrow.toPrelaxDoubleFunctor.mapHomFunctor a b) G
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)
    (NatIso.ofComponents (fun _ =>
        { hom := ⟨Iff.rfl⟩
          inv := ⟨Iff.rfl⟩
          hom_inv_id := Subsingleton.elim _ _
          inv_hom_id := Subsingleton.elim _ _ })
      fun _ => Subsingleton.elim _ _)).isEquivalence_functor

/-- `fromTerminalToArrow` is an equivalence on tight categories and on every hom-category, yet it
cannot be the forward part of an equivalence in `DblCat`, since `TwoObjectsArrow` contains a
loose arrow from `arrowLeft` to `arrowRight` with no cell from any identity loose arrow. -/
theorem not_exists_equivalence_fromTerminalToArrow :
    ¬ ∃ e : Bicategory.Equivalence DblCat.terminal (DblCat.of TwoObjectsArrow),
      e.hom = fromTerminalToArrow := by
  rintro ⟨e, he⟩
  let Y : LooseArrow TwoObjectsArrow := ⟨arrowLeft, arrowRight, ⟨by decide⟩⟩
  obtain ⟨X, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage e.toLooseArrow.functor Y
  have hsrc : (e.toLooseArrow.functor.obj X).src = arrowLeft :=
    congrArg (fun (F : DblCat.terminal.{0, 0, 0} ⟶ DblCat.of TwoObjectsArrow) =>
      F.obj X.src) he
  have htgt : (e.toLooseArrow.functor.obj X).tgt = arrowLeft :=
    congrArg (fun (F : DblCat.terminal.{0, 0, 0} ⟶ DblCat.of TwoObjectsArrow) =>
      F.obj X.tgt) he
  have h : (e.toLooseArrow.functor.obj X).src = (e.toLooseArrow.functor.obj X).tgt ↔
      arrowLeft = arrowRight := φ.hom.cell.down
  exact arrowLeft_ne_arrowRight (h.mp (hsrc.trans htgt.symm))

end TauCeti.NonEquipment
