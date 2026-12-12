/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.CodiscreteCategory
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Instances
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Terminal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Flat
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Strict

/-!
# A double category equivalent to the terminal one that is not an equipment

For a type `α`, `CodiscreteTightDouble α` is the strict pseudo double category whose tight
category is the codiscrete category on `α` (exactly one tight arrow between any two objects),
whose only loose arrows are the loose identities, and which has exactly one cell for each
boundary that has a loose arrow on top and bottom. Every hom-category of `DblCat` into it has
exactly one morphism between any two pseudo double functors, and for `α : Type` it is equivalent
in `DblCat` to the terminal double category exactly when `α` is inhabited.

A tight arrow `a ⟶ b` has a companion or a conjoint only when `a = b`, since a companion is a
loose arrow from `a` to `b`. So `CodiscreteTightDouble α` is an equipment exactly when `α` is a
subsingleton. For `α = Bool` this shows that the equipment property is not invariant under
equivalence of pseudo double categories: the terminal double category is an equipment, while
the equivalent `CodiscreteTightDouble Bool` is not, because its tight isomorphism between the
two objects has no companion.

## Main declarations

* `TauCeti.CodiscreteTightDouble`: the pseudo double category described above.
* `TauCeti.CodiscreteTightDouble.equivalenceTerminal` and
  `TauCeti.CodiscreteTightDouble.nonempty_equivalence_terminal_iff`: its equivalence with the
  terminal double category in `DblCat`.
* `TauCeti.CodiscreteTightDouble.nonempty_companion_iff` and
  `TauCeti.CodiscreteTightDouble.nonempty_conjoint_iff`: a tight arrow has a companion, or a
  conjoint, iff its source and target are equal.
* `TauCeti.CodiscreteTightDouble.isEquipment_iff`: it is an equipment iff `α` is a subsingleton.
* `TauCeti.DblCat.exists_equivalence_isEquipment_not_isEquipment`: being an equipment is not
  invariant under equivalence in `DblCat`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 7.8 and Corollary 7.9.
-/

public section

universe u w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-- The pseudo double category whose tight category is the codiscrete category on `α`, whose only
loose arrows are loose identities, and whose cells are unique whenever their top and bottom loose
arrows exist. -/
-- Exposed because the compiler must see that this type synonym is `Codiscrete α`.
@[expose]
def CodiscreteTightDouble (α : Type u) : Type u := Codiscrete α

namespace CodiscreteTightDouble

variable {α : Type u}

instance : Category.{0} (CodiscreteTightDouble α) :=
  inferInstanceAs (Category (Codiscrete α))

/-- The object of `CodiscreteTightDouble α` given by an element of `α`. -/
def of (a : α) : CodiscreteTightDouble α := Codiscrete.mk a

/-- The element of `α` underlying an object of `CodiscreteTightDouble α`. -/
def as (a : CodiscreteTightDouble α) : α := Codiscrete.as a

@[simp]
theorem as_of (a : α) : (of a).as = a := (rfl)

@[simp]
theorem of_as (a : CodiscreteTightDouble α) : of a.as = a := (rfl)

theorem as_injective : Function.Injective (as : CodiscreteTightDouble α → α) :=
  fun a b h ↦ by rw [← of_as a, ← of_as b, h]

/-- Between two objects there is exactly one tight arrow. -/
instance uniqueHom (a b : CodiscreteTightDouble α) : Unique (a ⟶ b) :=
  inferInstanceAs (Unique (Codiscrete.mk a.as ⟶ Codiscrete.mk b.as))

instance isThin : Quiver.IsThin (CodiscreteTightDouble α) := fun _ _ ↦ inferInstance

/-- Every tight arrow is an isomorphism. -/
instance isGroupoid : IsGroupoid (CodiscreteTightDouble α) where
  all_isIso _ := ⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

instance [Subsingleton α] : Subsingleton (CodiscreteTightDouble α) :=
  ⟨fun _ _ ↦ as_injective (Subsingleton.elim _ _)⟩

/-- The pseudo double category structure: a loose arrow from `a` to `b` is a proof of `a = b`,
and every cell is unique. -/
instance instPseudoDoubleCategoryStruct :
    PseudoDoubleCategoryStruct.{u, 0, w, x} (CodiscreteTightDouble α) where
  Loose a b := ULift.{w} (PLift (a = b))
  Cell _ _ _ _ := PUnit.{x + 1}
  looseId _ := ⟨⟨rfl⟩⟩
  looseComp m n := ⟨⟨m.down.down.trans n.down.down⟩⟩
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

instance instPseudoDoubleCategory :
    PseudoDoubleCategory.{u, 0, w, x} (CodiscreteTightDouble α) where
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

/-- A loose arrow from `a` to `b` is the same as a proof of `a = b`. -/
def looseEquiv (a b : CodiscreteTightDouble α) :
    Loose.{u, 0, w, x} a b ≃ PLift (a = b) :=
  Equiv.ulift

theorem eq_of_loose {a b : CodiscreteTightDouble α} (m : Loose.{u, 0, w, x} a b) : a = b :=
  (looseEquiv.{u, w, x} a b m).down

instance subsingletonLoose (a b : CodiscreteTightDouble α) :
    Subsingleton (Loose.{u, 0, w, x} a b) :=
  (looseEquiv.{u, w, x} a b).subsingleton

instance uniqueCell {a b c d : CodiscreteTightDouble α} (m : Loose.{u, 0, w, x} a b)
    (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) : Unique (Cell m n f g) :=
  inferInstanceAs (Unique PUnit.{x + 1})

instance isFlat : IsFlat.{u, 0, w, x} (CodiscreteTightDouble α) where
  subsingleton_cell := inferInstance

/-- `CodiscreteTightDouble α` is a strict double category. -/
instance strict : PseudoDoubleCategory.Strict.{u, 0, w, x} (CodiscreteTightDouble α) where
  looseId_looseComp _ := Subsingleton.elim _ _
  looseComp_looseId _ := Subsingleton.elim _ _
  looseComp_assoc _ _ _ := Subsingleton.elim _ _
  leftUnitor_eqToHom _ := rfl
  rightUnitor_eqToHom _ := rfl
  associator_eqToHom _ _ _ := rfl

/-! ### Companions and conjoints -/

/-- A tight arrow `a ⟶ b` has a companion iff `a = b`. -/
theorem nonempty_companion_iff {a b : CodiscreteTightDouble α} (f : a ⟶ b) :
    Nonempty (Companion.{u, 0, w, x} f) ↔ a = b := by
  refine ⟨fun ⟨F⟩ ↦ eq_of_loose.{u, w, x} F.loose, fun h ↦ ?_⟩
  subst h
  exact ⟨(Companion.id a).cast (Subsingleton.elim _ f)⟩

/-- A tight arrow `a ⟶ b` has a conjoint iff `a = b`. -/
theorem nonempty_conjoint_iff {a b : CodiscreteTightDouble α} (f : a ⟶ b) :
    Nonempty (Conjoint.{u, 0, w, x} f) ↔ a = b := by
  refine ⟨fun ⟨G⟩ ↦ (eq_of_loose.{u, w, x} G.loose).symm, fun h ↦ ?_⟩
  subst h
  exact ⟨(Conjoint.id a).cast (Subsingleton.elim _ f)⟩

/-- `CodiscreteTightDouble α` is an equipment iff `α` is a subsingleton. -/
theorem isEquipment_iff :
    IsEquipment.{u, 0, w, x} (CodiscreteTightDouble α) ↔ Subsingleton α := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun _ ↦ IsEquipment.of_subsingleton_isThin⟩
  have hab := (nonempty_companion_iff _).1 (h.nonempty_companion (default : of a ⟶ of b))
  simpa using congrArg as hab

/-! ### Tight transformations into `CodiscreteTightDouble α` -/

section TightTrans

variable {D : Type*} [Category* D] [PseudoDoubleCategory D]

/-- Any two pseudo double functors into `CodiscreteTightDouble α` have a tight transformation
between them, with the unique tight arrows and cells as components. -/
instance uniqueTightTrans (F G : PseudoDoubleFunctor D (CodiscreteTightDouble.{u} α)) :
    Unique (F ⟶ G) where
  default :=
    { app _ := default
      naturality _ _ _ := Subsingleton.elim _ _
      appLoose _ := PUnit.unit
      naturality_cell _ := rfl
      mapUnit_compat _ := rfl
      mapComp_compat _ _ := rfl }
  uniq _ := LaxTightTrans.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)

/-- Any two pseudo double functors into `CodiscreteTightDouble α` are isomorphic, by the unique
tight transformations between them. -/
def tightTransIso (F G : PseudoDoubleFunctor D (CodiscreteTightDouble.{u} α)) : F ≅ G :=
  ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end TightTrans

/-! ### The equivalence with the terminal double category -/

section Terminal

variable {α : Type}

/-- The strict double functor from the terminal double category picking the object `of a`. -/
def fromTerminal (a : α) :
    StrictPseudoDoubleFunctor.{0, 0, w, x, 0, 0, w, x} (Discrete PUnit.{1})
      (CodiscreteTightDouble α) where
  toFunctor := (Functor.const _).obj (of a)
  mapLoose _ := looseId _
  mapCell _ := PUnit.unit
  mapCell_id _ := rfl
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := CellIso.refl _
  mapComp _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  mapUnit_naturality _ := rfl
  mapComp_naturality _ _ := rfl
  mapComp_assoc _ _ _ := rfl
  mapUnit_left _ := rfl
  mapUnit_right _ := rfl
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := Subsingleton.elim _ _
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := rfl

/-- For `a : α`, the equivalence in `DblCat` between `CodiscreteTightDouble α` and the terminal
double category whose inverse picks the object `of a`. -/
def equivalenceTerminal (a : α) :
    Bicategory.Equivalence (DblCat.of.{0, 0, w, x} (CodiscreteTightDouble α))
      DblCat.terminal.{0, w, x} where
  hom := (StrictPseudoDoubleFunctor.toTerminal _).toPseudoDoubleFunctor
  inv := (fromTerminal a).toPseudoDoubleFunctor
  unit := tightTransIso _ _
  counit := eqToIso ((PseudoDoubleFunctor.subsingletonToTerminal _).elim _ _)
  left_triangle :=
    Iso.ext ((PseudoDoubleFunctor.uniqueToTerminalHom _ _ _).instSubsingleton.elim _ _)

/-- `CodiscreteTightDouble α` is equivalent in `DblCat` to the terminal double category iff `α` is
inhabited. -/
theorem nonempty_equivalence_terminal_iff :
    Nonempty (Bicategory.Equivalence (DblCat.of.{0, 0, w, x} (CodiscreteTightDouble α))
      DblCat.terminal.{0, w, x}) ↔ Nonempty α :=
  ⟨fun ⟨e⟩ ↦ ⟨(e.inv.obj ⟨PUnit.unit⟩).as⟩, fun ⟨a⟩ ↦ ⟨equivalenceTerminal a⟩⟩

end Terminal

end CodiscreteTightDouble

/-- Being an equipment is not invariant under equivalence in `DblCat`: the terminal double
category is an equipment, and `CodiscreteTightDouble Bool` is equivalent to it but is not an
equipment. -/
theorem DblCat.exists_equivalence_isEquipment_not_isEquipment :
    ∃ D E : DblCat.{0, 0, w, x}, Nonempty (Bicategory.Equivalence D E) ∧ IsEquipment E ∧
      ¬ IsEquipment D :=
  ⟨.of (CodiscreteTightDouble Bool), DblCat.terminal,
    ⟨CodiscreteTightDouble.equivalenceTerminal true⟩, isEquipment_discretePUnit,
    fun h ↦ Bool.false_ne_true <| (CodiscreteTightDouble.isEquipment_iff.1 h).elim _ _⟩

end TauCeti
