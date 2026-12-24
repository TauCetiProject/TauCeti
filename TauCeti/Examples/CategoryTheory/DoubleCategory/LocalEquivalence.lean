/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Equivalence
public import TauCeti.CategoryTheory.DoubleCategory.Examples.NonEquipment
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Flat

/-!
# Sharpness counterexamples for local equivalences of pseudo double categories

Shulman's hom-category criterion (`TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`)
characterizes equivalences out of an equipment into a pseudo double category whose source–target
functor is an isofibration in terms of equivalences on the tight category and on all globular
hom-categories. Neither implication holds for arbitrary pseudo double categories:

1. **Failure of `⇒`**: `NonEquipment.terminalEquivalence` is an equivalence in `DblCat` from
   `NonEquipment.TwoObjects` to the terminal double category `Discrete PUnit`, yet the hom-category
   functor from `NonEquipment.left` to `NonEquipment.right` is not an equivalence because the
   source hom-category is empty. Consequently `srcTgt NonEquipment.TwoObjects` is not an
   isofibration.
2. **Failure of `⇐`**: `ExtraLooseDouble` is a flat pseudo double category on `Codiscrete Bool`
   with one loose identity on each object and one additional loose endomorphism `extra` on `right`
   having no cells to or from any loose identity. The inclusion `fromTerminal` from
   `Discrete PUnit` at `left` is an equivalence on tight categories and on every globular
   hom-category, yet does not extend to an equivalence in `DblCat` because `extra` is not in the
   essential image on loose arrows. Consequently `srcTgt ExtraLooseDouble` is not an isofibration
   and `ExtraLooseDouble` is not an equipment.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Corollary 7.9.
-/

public section

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Failure of `⇒` for arbitrary pseudo double categories -/

namespace NonEquipment

/-- The equivalence `NonEquipment.terminalEquivalence` fails to be an equivalence on the globular
hom-category from `left` to `right`, since that hom-category is empty while the target is not. -/
theorem not_isEquivalence_terminalEquivalence_mapHomFunctor :
    ¬ (terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor left right).IsEquivalence := by
  intro h
  have := h
  let m :=
    (terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor left right).objPreimage
      (looseId.{0, 0, 0, 0} (Discrete.mk.{0} PUnit.unit.{1}))
  exact left_ne_right ((nonempty_loose_iff.{0} left right).mp ⟨m⟩)

/-- The source–target functor of `NonEquipment.TwoObjects` is not an isofibration. -/
theorem not_isIsofibration_srcTgt_twoObjects :
    ¬ (PseudoDoubleCategory.srcTgt TwoObjects).IsIsofibration := by
  intro h
  have : (PseudoDoubleCategory.srcTgt (DblCat.of TwoObjects)).IsIsofibration := h
  exact not_isEquivalence_terminalEquivalence_mapHomFunctor
    (terminalEquivalence.isEquivalence_hom_mapHomFunctor left right)

/-- An equivalence in `DblCat` into an equipment need not induce equivalences on all globular
hom-categories when its domain is not an equipment. -/
theorem exists_equivalence_not_forall_isEquivalence_mapHomFunctor :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (e : Bicategory.Equivalence D E),
      IsEquipment E ∧
        ¬ ∀ a b : D, (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  ⟨DblCat.of TwoObjects, DblCat.terminal, terminalEquivalence, isEquipment_discretePUnit,
    fun h => not_isEquivalence_terminalEquivalence_mapHomFunctor (h left right)⟩

end NonEquipment

/-! ### Failure of `⇐` for arbitrary pseudo double categories -/

/-- A codiscrete two-object double category whose only loose arrows are the two loose identities
and one extra loose endomorphism on `right` with no cells to or from loose identities. Exposed so
`Codiscrete` constructors apply directly, matching `NonEquipment.TwoObjects`. -/
@[expose]
def ExtraLooseDouble : Type := Codiscrete Bool

namespace ExtraLooseDouble

instance : Category ExtraLooseDouble := Codiscrete.instCategory Bool

instance (a b : ExtraLooseDouble) : Unique (a ⟶ b) := Codiscrete.uniqueHom a b

/-- The object `false`, on which the only loose arrow is the loose identity. -/
def left : ExtraLooseDouble := Codiscrete.mk false

/-- The object `true`, which carries the additional loose endomorphism `extra`. -/
def right : ExtraLooseDouble := Codiscrete.mk true

/-- The two objects `left` and `right` are distinct. -/
theorem left_ne_right : left ≠ right := by
  intro h
  have := congrArg Codiscrete.as h
  cases this

/-- Loose arrows of `ExtraLooseDouble`: lifted object equalities tagged with whether the arrow is
the extra loose endomorphism on `right`. -/
@[ext]
structure Proarrow (a b : ExtraLooseDouble) where
  /-- Equality of the endpoints. -/
  eq : a = b
  /-- `true` for the extra loose endomorphism on `right`, `false` for loose identities. -/
  isExtra : Bool
  /-- The extra loose arrow only exists at `right`. -/
  eq_right_of_isExtra : isExtra = true → a = right

/-- The extra loose endomorphism on `right`. -/
def extra : Proarrow right right := ⟨rfl, true, fun _ => rfl⟩

/-- `extra` is tagged with `isExtra = true`. -/
@[simp]
theorem extra_isExtra : extra.isExtra = true := (rfl)

/-- Loose composition by disjunction of `isExtra` flags, with cells witnessing equality of
`isExtra` flags. -/
instance : PseudoDoubleCategoryStruct ExtraLooseDouble where
  Loose := Proarrow
  Cell m n _ _ := PLift (m.isExtra = n.isExtra)
  looseId _ := ⟨rfl, false, by simp⟩
  looseComp m n := ⟨m.eq.trans n.eq, m.isExtra || n.isExtra, fun h => by
    rcases (Bool.or_eq_true _ _).mp h with hm | hn
    · exact m.eq_right_of_isExtra hm
    · exact m.eq.trans (n.eq_right_of_isExtra hn)⟩
  cellId _ := ⟨rfl⟩
  vcomp α β _ _ := ⟨α.down.trans β.down⟩
  unitCell _ := ⟨rfl⟩
  hcomp α β := ⟨congrArg₂ (· || ·) α.down β.down⟩
  leftUnitor _ := ⟨by simp⟩
  leftUnitorInv _ := ⟨by simp⟩
  rightUnitor _ := ⟨by simp⟩
  rightUnitorInv _ := ⟨by simp⟩
  associator _ _ _ := ⟨by simp [Bool.or_assoc]⟩
  associatorInv _ _ _ := ⟨by simp [Bool.or_assoc]⟩

/-- Every cell type of `ExtraLooseDouble` is a subsingleton. -/
instance : IsFlat ExtraLooseDouble :=
  ⟨fun {_ _ _ _ _ _ _ _} => inferInstanceAs (Subsingleton (PLift _))⟩

/-- The lawful pseudo double category structure on `ExtraLooseDouble`, derived from flatness. -/
instance : PseudoDoubleCategory ExtraLooseDouble :=
  PseudoDoubleCategory.ofFlat ExtraLooseDouble

/-- There is a loose arrow in `ExtraLooseDouble` iff its endpoints are equal. -/
@[simp]
theorem nonempty_loose_iff (a b : ExtraLooseDouble) : Nonempty (Loose a b) ↔ a = b :=
  ⟨fun ⟨m⟩ => m.eq, fun h => ⟨⟨h, false, by simp⟩⟩⟩

/-- Loose identities have `isExtra = false`. -/
@[simp]
theorem looseId_isExtra (a : ExtraLooseDouble) : (looseId a).isExtra = false := (rfl)

/-- Loose composition combines `isExtra` flags with `Bool.or`. -/
@[simp]
theorem looseComp_isExtra {a b c : ExtraLooseDouble} (m : Loose a b) (n : Loose b c) :
    (m ⊙ n).isExtra = (m.isExtra || n.isExtra) := (rfl)

/-- A cell between `m` and `n` exists in `ExtraLooseDouble` iff `m.isExtra = n.isExtra`. -/
@[simp]
theorem nonempty_cell_iff {a b c d : ExtraLooseDouble} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} :
    Nonempty (Cell m n f g) ↔ m.isExtra = n.isExtra :=
  ⟨fun ⟨α⟩ => α.down, fun h => ⟨⟨h⟩⟩⟩

/-- The only loose arrow from `left` to `left` is the loose identity. -/
theorem eq_looseId_of_left (m : Loose left left) : m = looseId left := by
  refine Proarrow.ext ?_
  cases hm : m.isExtra
  · rfl
  · exact (left_ne_right (m.eq_right_of_isExtra hm)).elim

/-- There is no cell from any loose identity to `extra`. -/
theorem isEmpty_cell_looseId_extra {a : ExtraLooseDouble} (f : a ⟶ right) (g : a ⟶ right) :
    IsEmpty (Cell (looseId a) extra f g) :=
  ⟨fun α => by
    have h : false = true := (nonempty_cell_iff.mp ⟨α⟩)
    cases h⟩

/-- The inclusion of the terminal double category at `left`. Exposed so `fromTerminal.obj`
reduces definitionally to `left` in `fromTerminal_mapLoose` and hom-category instances. -/
@[expose]
def fromTerminal :
    PseudoDoubleFunctor.{0, 0, 0, 0, 0, 0, 0, 0} (Discrete PUnit.{1}) ExtraLooseDouble where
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

/-- The underlying tight functor of `fromTerminal` is `Functor.fromPUnit left`. -/
@[simp]
theorem fromTerminal_toFunctor : fromTerminal.toFunctor = Functor.fromPUnit left := (rfl)

/-- `fromTerminal` sends the unique object to `left`. -/
theorem fromTerminal_obj (a : Discrete PUnit.{1}) : fromTerminal.obj a = left := (rfl)

/-- `fromTerminal` sends every loose arrow to `looseId left`. -/
@[simp]
theorem fromTerminal_mapLoose {a b : Discrete PUnit.{1}} (m : Loose a b) :
    fromTerminal.mapLoose m = looseId left := (rfl)

/-- The tight functor underlying `fromTerminal` is an equivalence of categories. -/
instance isEquivalence_fromTerminal_toFunctor : fromTerminal.toFunctor.IsEquivalence where
  faithful := ⟨fun _ => @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _⟩
  full := ⟨fun _ => ⟨⟨Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun y => ⟨⟨()⟩, ⟨Codiscrete.iso left y⟩⟩⟩

/-- `fromTerminal` induces an equivalence on the unique globular hom-category. -/
instance isEquivalence_fromTerminal_mapHomFunctor (a b : Discrete PUnit.{1}) :
    (fromTerminal.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence where
  faithful := ⟨fun _ => @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit.{1})) _ _⟩
  full := ⟨fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun m => ⟨PUnit.unit, ⟨eqToIso (eq_looseId_of_left m).symm⟩⟩⟩

/-- `fromTerminal` does not extend to an equivalence in `DblCat` because `extra` does not lie in
the essential image of `fromTerminal.mapLooseArrow`. -/
theorem not_exists_equivalence_fromTerminal :
    ¬ ∃ e : Bicategory.Equivalence DblCat.terminal.{0, 0, 0} (DblCat.of ExtraLooseDouble),
      e.hom = fromTerminal := by
  rintro ⟨e, he⟩
  have : (fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow).EssSurj := by
    rw [← he, ← e.toLooseArrow_functor]
    infer_instance
  let Y : LooseArrow ExtraLooseDouble := ⟨right, right, extra⟩
  let i := fromTerminal.toPrelaxDoubleFunctor.mapLooseArrow.objObjPreimageIso Y
  exact (isEmpty_cell_looseId_extra i.hom.left i.hom.right).false i.hom.cell

/-- The source–target functor of `ExtraLooseDouble` is not an isofibration. -/
theorem not_isIsofibration_srcTgt :
    ¬ (PseudoDoubleCategory.srcTgt ExtraLooseDouble).IsIsofibration := by
  intro h
  have : (PseudoDoubleCategory.srcTgt (DblCat.of ExtraLooseDouble)).IsIsofibration := h
  have : IsEquipment DblCat.terminal.{0, 0, 0} := isEquipment_discretePUnit.{0, 0, 0}
  exact not_exists_equivalence_fromTerminal
    ((DblCat.exists_equivalence_hom_eq_iff_of_isEquipment
      (D := DblCat.terminal.{0, 0, 0}) (E := DblCat.of ExtraLooseDouble) fromTerminal).mpr
      ⟨isEquivalence_fromTerminal_toFunctor,
        fun a b => isEquivalence_fromTerminal_mapHomFunctor a b⟩)

/-- `ExtraLooseDouble` is not an equipment. -/
theorem not_isEquipment : ¬ IsEquipment ExtraLooseDouble := by
  intro _
  exact not_isIsofibration_srcTgt inferInstance

/-- A pseudo double functor out of an equipment that is an equivalence on tight categories and on
every globular hom-category need not extend to an equivalence in `DblCat` when the target
source–target functor is not an isofibration. -/
theorem exists_mapHomFunctor_isEquivalence_not_equivalence :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      IsEquipment D ∧ F.toFunctor.IsEquivalence ∧
        (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
        ¬ ∃ e : Bicategory.Equivalence D E, e.hom = F :=
  ⟨DblCat.terminal.{0, 0, 0}, DblCat.of ExtraLooseDouble, fromTerminal,
    isEquipment_discretePUnit.{0, 0, 0}, isEquivalence_fromTerminal_toFunctor,
    fun a b => isEquivalence_fromTerminal_mapHomFunctor a b,
    not_exists_equivalence_fromTerminal⟩

end ExtraLooseDouble

end TauCeti
