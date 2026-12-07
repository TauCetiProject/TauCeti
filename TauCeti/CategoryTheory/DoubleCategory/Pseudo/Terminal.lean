/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The terminal pseudo double category

The discrete one-object category `Discrete PUnit.{u + 1}` carries a unique pseudo double category
structure whose loose arrows and cells are singletons (`PUnit.{u + 1}`). Every cell is invertible,
its loose bicategory `LooseBicat (Discrete PUnit.{u + 1})` is strict, and each globular
hom-category `LooseHom a b` is equivalent to `Discrete PUnit.{u + 1}`.

## Main declarations

* `TauCeti.instPseudoDoubleCategoryDiscretePUnit`: the terminal pseudo double category on
  `Discrete PUnit.{u + 1}`.
* `TauCeti.PseudoDoubleCategory.Terminal.isIsoCell`: every cell in the terminal pseudo double
  category is invertible.
* `TauCeti.PseudoDoubleCategory.Terminal.strictLooseBicat`: `LooseBicat (Discrete PUnit.{u + 1})`
  is a strict bicategory.
* `TauCeti.PseudoDoubleCategory.Terminal.looseHomEquivDiscretePUnit`: equivalence between each
  globular hom-category `LooseHom a b` and `Discrete PUnit.{u + 1}`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
-/

public section

universe u

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

/-- The terminal pseudo double category operations on `Discrete PUnit.{u + 1}`. -/
instance instPseudoDoubleCategoryStructDiscretePUnit :
    PseudoDoubleCategoryStruct.{u, u, u, u} (Discrete PUnit.{u + 1}) where
  Loose _ _ := PUnit.{u + 1}
  Cell _ _ _ _ := PUnit.{u + 1}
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

/-- The terminal pseudo double category on `Discrete PUnit.{u + 1}`. -/
instance instPseudoDoubleCategoryDiscretePUnit :
    PseudoDoubleCategory.{u, u, u, u} (Discrete PUnit.{u + 1}) where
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

namespace PseudoDoubleCategory.Terminal

instance uniqueLoose (a b : Discrete PUnit.{u + 1}) : Unique (Loose a b) :=
  inferInstanceAs (Unique PUnit.{u + 1})

instance uniqueCell {a b c d : Discrete PUnit.{u + 1}}
    (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) : Unique (Cell m n f g) :=
  inferInstanceAs (Unique PUnit.{u + 1})

instance isIsoCell {a b c d : Discrete PUnit.{u + 1}}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g]
    (α : Cell m n f g) : IsIsoCell α :=
  ⟨⟨PUnit.unit, rfl, rfl⟩⟩

instance strictLooseBicat : Bicategory.Strict (LooseBicat (Discrete PUnit.{u + 1})) where
  id_comp _ := Subsingleton.elim (α := PUnit.{u + 1}) _ _
  comp_id _ := Subsingleton.elim (α := PUnit.{u + 1}) _ _
  assoc _ _ _ := Subsingleton.elim (α := PUnit.{u + 1}) _ _
  leftUnitor_eqToIso _ := Iso.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  rightUnitor_eqToIso _ := Iso.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  associator_eqToIso _ _ _ := Iso.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)

/-- Equivalence between each globular hom-category `LooseHom a b` of the terminal pseudo double
category and `Discrete PUnit.{u + 1}`. The body is exposed so `functor` and `inverse` compute in
hom-category statements. -/
@[expose]
def looseHomEquivDiscretePUnit (a b : Discrete PUnit.{u + 1}) :
    LooseHom a b ≌ Discrete PUnit.{u + 1} where
  functor :=
    { obj := fun _ => Discrete.mk PUnit.unit
      map := fun _ => 𝟙 (Discrete.mk PUnit.unit) }
  inverse :=
    { obj := fun _ => (PUnit.unit : LooseHom a b)
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => by simp }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)

@[simp]
theorem looseHomEquivDiscretePUnit_functor_obj (a b : Discrete PUnit.{u + 1}) (m : LooseHom a b) :
    (looseHomEquivDiscretePUnit a b).functor.obj m = Discrete.mk PUnit.unit := (rfl)

@[simp]
theorem looseHomEquivDiscretePUnit_inverse_obj (a b : Discrete PUnit.{u + 1})
    (x : Discrete PUnit.{u + 1}) :
    (looseHomEquivDiscretePUnit a b).inverse.obj x = (PUnit.unit : LooseHom a b) := (rfl)

end PseudoDoubleCategory.Terminal

end TauCeti
