/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal.Basic

/-!
# Tight thinness is necessary for the monoidal correspondence

On the one-object category `CategoryTheory.SingleObj M` of a monoid `M` with a non-identity
element (such as `M = ℕ`), `TauCeti.SingleObjFull M` and `TauCeti.SingleObjDiag M` have
monoidally equivalent globular hom-categories `EndMonoidal`, yet a nonempty cell type in the
former and an empty cell type in the latter over the same non-identity tight frame `(f, 𝟙)`.
Thus tight thinness is essential when recovering all cells from the endomorphism monoidal category.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
-/

public section

universe u

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct LooseBicat
open scoped PseudoDoubleCategoryStruct MonoidalCategory

/-- Wrapper around `CategoryTheory.SingleObj M` carrying a pseudo double category with a unique
cell for every boundary, including non-identity tight frames. -/
@[ext]
structure SingleObjFull (M : Type u) where
  /-- The underlying object of `SingleObj M`. -/
  obj : SingleObj M

/-- Wrapper around `CategoryTheory.SingleObj M` carrying a pseudo double category whose cells
exist only when the left and right tight frames are equal. -/
@[ext]
structure SingleObjDiag (M : Type u) where
  /-- The underlying object of `SingleObj M`. -/
  obj : SingleObj M

section SingleObjInstances

variable (M : Type u) [Monoid M]

instance : Unique (SingleObjFull M) where
  default := ⟨SingleObj.star M⟩
  uniq := by rintro ⟨⟨⟩⟩; rfl

instance : Unique (SingleObjDiag M) where
  default := ⟨SingleObj.star M⟩
  uniq := by rintro ⟨⟨⟩⟩; rfl

instance : Category.{u} (SingleObjFull M) where
  Hom a b := a.obj ⟶ b.obj
  id a := 𝟙 a.obj
  comp f g := f ≫ g

instance : Category.{u} (SingleObjDiag M) where
  Hom a b := a.obj ⟶ b.obj
  id a := 𝟙 a.obj
  comp f g := f ≫ g

/-- Pseudo double category data with a unique loose arrow and a `PUnit` cell at every boundary. -/
instance : PseudoDoubleCategoryStruct.{0, u, 0, 0} (SingleObjFull M) where
  Loose _ _ := PUnit
  Cell _ _ _ _ := PUnit
  looseId _ := PUnit.unit
  looseComp _ _ := PUnit.unit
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

/-- Every boundary has one cell, so all pseudo double category laws hold. -/
instance : PseudoDoubleCategory.{0, u, 0, 0} (SingleObjFull M) where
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

/-- Pseudo double category data with a unique loose arrow and cells `PLift (f = g)`. -/
instance : PseudoDoubleCategoryStruct.{0, u, 0, 0} (SingleObjDiag M) where
  Loose _ _ := PUnit
  Cell _ _ f g := PLift (f = g)
  looseId _ := PUnit.unit
  looseComp _ _ := PUnit.unit
  cellId _ := ⟨rfl⟩
  vcomp α β hf hg := ⟨hf.symm.trans ((congrArg₂ (· ≫ ·) α.down β.down).trans hg)⟩
  unitCell _ := ⟨rfl⟩
  hcomp α β := ⟨α.down.trans β.down⟩
  leftUnitor _ := ⟨rfl⟩
  leftUnitorInv _ := ⟨rfl⟩
  rightUnitor _ := ⟨rfl⟩
  rightUnitorInv _ := ⟨rfl⟩
  associator _ _ _ := ⟨rfl⟩
  associatorInv _ _ _ := ⟨rfl⟩

/-- Every cell type in `SingleObjDiag M` is a subsingleton. -/
instance SingleObjDiag.subsingletonCell {M : Type u} [Monoid M]
    {a b c d : SingleObjDiag M} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) :
    Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (f = g)))

/-- Equality of tight frames is preserved by composition and supplies all coherence cells. -/
instance : PseudoDoubleCategory.{0, u, 0, 0} (SingleObjDiag M) where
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

/-- Any two morphisms in `EndMonoidal` of `LooseBicat (SingleObjDiag M)` are equal. -/
theorem singleObjDiag_endHom_eq {M : Type u} [Monoid M]
    {X Y : EndMonoidal (⟨⟨SingleObj.star M⟩⟩ : LooseBicat (SingleObjDiag M))} (α β : X ⟶ Y) :
    α = β :=
  (SingleObjDiag.subsingletonCell
    (X : Loose (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟨SingleObj.star M⟩)
    (Y : Loose (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟨SingleObj.star M⟩) (𝟙 _) (𝟙 _)).elim α β

/-- The globular endomorphism monoidal categories of `SingleObjFull M` and `SingleObjDiag M`
are equivalent as categories (and monoidal categories). -/
@[expose]
def singleObjFullDiagEndEquivalence :
    EndMonoidal (⟨⟨SingleObj.star M⟩⟩ : LooseBicat (SingleObjFull M)) ≌
      EndMonoidal (⟨⟨SingleObj.star M⟩⟩ : LooseBicat (SingleObjDiag M)) where
  functor :=
    { obj _ := PUnit.unit
      map _ := ⟨rfl⟩ }
  inverse :=
    { obj _ := PUnit.unit
      map _ := PUnit.unit }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ singleObjDiag_endHom_eq _ _)

/-- The equivalence of globular endomorphism categories preserves their monoidal structures. -/
instance : (singleObjFullDiagEndEquivalence M).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ singleObjDiag_endHom_eq _ _
      μIso_hom_natural_right := fun _ _ ↦ singleObjDiag_endHom_eq _ _
      associativity := fun _ _ _ ↦ singleObjDiag_endHom_eq _ _
      left_unitality := fun _ ↦ singleObjDiag_endHom_eq _ _
      right_unitality := fun _ ↦ singleObjDiag_endHom_eq _ _ }

/-- The full example has a cell over every frame `(f, 𝟙)`. -/
theorem singleObjFull_cell_nonempty
    (f : (⟨SingleObj.star M⟩ : SingleObjFull M) ⟶ ⟨SingleObj.star M⟩) :
    Nonempty (Cell (D := SingleObjFull M)
      (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
      (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
      PUnit.unit PUnit.unit f (𝟙 (⟨SingleObj.star M⟩ : SingleObjFull M))) :=
  ⟨PUnit.unit⟩

/-- The diagonal example has no cell over `(f, 𝟙)` when `f` is not the identity. -/
theorem singleObjDiag_cell_isEmpty_of_ne
    {f : (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟶ ⟨SingleObj.star M⟩} (hf : f ≠ 𝟙 _) :
    IsEmpty (Cell (D := SingleObjDiag M)
      (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
      (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
      PUnit.unit PUnit.unit f (𝟙 (⟨SingleObj.star M⟩ : SingleObjDiag M))) :=
  ⟨fun α ↦ hf α.down⟩

/-- For a non-identity tight arrow `f`, the cell types over `(f, 𝟙)` in `SingleObjFull M`
and `SingleObjDiag M` admit no bijection: the former is nonempty and the latter empty.
See `singleObjFullDiagEndEquivalence` for the monoidal equivalence of their globular categories. -/
theorem isEmpty_cell_equiv_singleObjFull_singleObjDiag
    {f : SingleObj.star M ⟶ SingleObj.star M} (hf : f ≠ 𝟙 _) :
    IsEmpty (Cell (D := SingleObjFull M)
      (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
      (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
      PUnit.unit PUnit.unit
      (f : (⟨SingleObj.star M⟩ : SingleObjFull M) ⟶ ⟨SingleObj.star M⟩)
      (𝟙 (⟨SingleObj.star M⟩ : SingleObjFull M)) ≃
      Cell (D := SingleObjDiag M)
        (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
        (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
        PUnit.unit PUnit.unit
        (f : (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟶ ⟨SingleObj.star M⟩)
        (𝟙 (⟨SingleObj.star M⟩ : SingleObjDiag M))) :=
  ⟨fun e ↦ (singleObjDiag_cell_isEmpty_of_ne M hf).false (e PUnit.unit)⟩

end SingleObjInstances

/-- Concrete witness on the multiplicative monoid `ℕ`: the non-identity endomorphism `0 ≠ 1`
gives non-bijective cell types over `(0, 𝟙)` in `SingleObjFull ℕ` and `SingleObjDiag ℕ`. -/
theorem isEmpty_cell_equiv_singleObjFull_singleObjDiag_nat :
    IsEmpty (Cell (D := SingleObjFull ℕ)
      (a := ⟨SingleObj.star ℕ⟩) (b := ⟨SingleObj.star ℕ⟩)
      (c := ⟨SingleObj.star ℕ⟩) (d := ⟨SingleObj.star ℕ⟩)
      PUnit.unit PUnit.unit
      (((0 : ℕ) : SingleObj.star ℕ ⟶ SingleObj.star ℕ) :
        (⟨SingleObj.star ℕ⟩ : SingleObjFull ℕ) ⟶ ⟨SingleObj.star ℕ⟩)
      (𝟙 (⟨SingleObj.star ℕ⟩ : SingleObjFull ℕ)) ≃
      Cell (D := SingleObjDiag ℕ)
        (a := ⟨SingleObj.star ℕ⟩) (b := ⟨SingleObj.star ℕ⟩)
        (c := ⟨SingleObj.star ℕ⟩) (d := ⟨SingleObj.star ℕ⟩)
        PUnit.unit PUnit.unit
        (((0 : ℕ) : SingleObj.star ℕ ⟶ SingleObj.star ℕ) :
          (⟨SingleObj.star ℕ⟩ : SingleObjDiag ℕ) ⟶ ⟨SingleObj.star ℕ⟩)
        (𝟙 (⟨SingleObj.star ℕ⟩ : SingleObjDiag ℕ))) :=
  isEmpty_cell_equiv_singleObjFull_singleObjDiag ℕ (by simp [SingleObj.id_as_one])

end TauCeti
