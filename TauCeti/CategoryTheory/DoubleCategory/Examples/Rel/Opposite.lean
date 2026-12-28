/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Rel.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Basic

/-!
# Transposition of the double category of relations

Transposing a relation reverses its loose direction and exchanges the two frames of a cell.
It therefore identifies the loose opposite of `RelDbl` with `RelDbl`, while preserving the
tight category of types and functions. The strict double functors `fromLooseOp` and `toLooseOp`
are mutually inverse, packaged as `looseOpIso`.

The construction uses `RelDbl.swapCellEquiv` on cells and the transposition laws for relational
composition. Both tight functors just insert or remove the `LooseOp` object wrapper.
-/

public section

universe u

namespace TauCeti.RelDbl

open _root_.CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-- Transposition identifies the loose opposite of relations with relations, leaving tight
arrows unchanged. -/
-- The object and loose maps compute in the dependent types of the projection lemmas.
@[expose]
def fromLooseOp : StrictPseudoDoubleFunctor (LooseOp RelDbl.{u}) RelDbl.{u} where
  toFunctor := LooseOp.unlopFunctor
  mapLoose R := Function.swap R.unlop
  mapCell α := swapCellEquiv α.unlop
  mapCell_id _ := IsFlat.subsingleton_cell.elim _ _
  mapCell_vcomp _ _ _ _ := IsFlat.subsingleton_cell.elim _ _
  mapUnit X := GlobularIso.eqToIso (swap_looseId X.unlop).symm
  mapComp R S := GlobularIso.eqToIso (swap_looseComp S.unlop R.unlop).symm
  mapUnit_naturality _ := IsFlat.subsingleton_cell.elim _ _
  mapComp_naturality _ _ := IsFlat.subsingleton_cell.elim _ _
  mapComp_assoc _ _ _ := IsFlat.subsingleton_cell.elim _ _
  mapUnit_left _ := IsFlat.subsingleton_cell.elim _ _
  mapUnit_right _ := IsFlat.subsingleton_cell.elim _ _
  mapLoose_id X := swap_looseId X.unlop
  mapLoose_comp R S := swap_looseComp S.unlop R.unlop
  mapUnit_eq_eqToIso _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

@[simp]
theorem fromLooseOp_obj (X : LooseOp RelDbl.{u}) : fromLooseOp.obj X = X.unlop := (rfl)

@[simp]
theorem fromLooseOp_map {X Y : LooseOp RelDbl.{u}} (f : X ⟶ Y) :
    fromLooseOp.map f = f.hom := (rfl)

@[simp]
theorem fromLooseOp_mapLoose {X Y : LooseOp RelDbl.{u}} (R : Loose X Y) :
    fromLooseOp.mapLoose R = Function.swap R.unlop := (rfl)

@[simp]
theorem fromLooseOp_mapCell {X Y Z W : LooseOp RelDbl.{u}}
    {R : Loose X Y} {S : Loose Z W} {f : X ⟶ Z} {g : Y ⟶ W} (α : Cell R S f g) :
    fromLooseOp.mapCell α = swapCellEquiv α.unlop := (rfl)

/-- The inverse transposition functor, regarding the transpose of a relation as a loose arrow
in the loose opposite. -/
-- The object and loose maps compute in the dependent types of the projection lemmas.
@[expose]
def toLooseOp : StrictPseudoDoubleFunctor RelDbl.{u} (LooseOp RelDbl.{u}) where
  toFunctor := LooseOp.lopFunctor
  mapLoose R := ⟨Function.swap R⟩
  mapCell α := ⟨swapCellEquiv α⟩
  mapCell_id _ := LooseOp.cell_ext (Subsingleton.elim _ _)
  mapCell_vcomp _ _ _ _ := LooseOp.cell_ext (Subsingleton.elim _ _)
  mapUnit X := GlobularIso.eqToIso (congrArg LooseOp.Loose.lop (swap_looseId X)).symm
  mapComp R S := GlobularIso.eqToIso (congrArg LooseOp.Loose.lop (swap_looseComp R S)).symm
  mapUnit_naturality _ := LooseOp.cell_ext (Subsingleton.elim _ _)
  mapComp_naturality _ _ := LooseOp.cell_ext (Subsingleton.elim _ _)
  mapComp_assoc _ _ _ := LooseOp.cell_ext (Subsingleton.elim _ _)
  mapUnit_left _ := LooseOp.cell_ext (Subsingleton.elim _ _)
  mapUnit_right _ := LooseOp.cell_ext (Subsingleton.elim _ _)
  mapLoose_id X := congrArg LooseOp.Loose.lop (swap_looseId X)
  mapLoose_comp R S := congrArg LooseOp.Loose.lop (swap_looseComp R S)
  mapUnit_eq_eqToIso _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

@[simp]
theorem toLooseOp_obj (X : RelDbl.{u}) : toLooseOp.obj X = LooseOp.lop X := (rfl)

@[simp]
theorem toLooseOp_map {X Y : RelDbl.{u}} (f : X ⟶ Y) :
    toLooseOp.map f = LooseOp.lopHom f := (rfl)

@[simp]
theorem toLooseOp_mapLoose {X Y : RelDbl.{u}} (R : Loose X Y) :
    toLooseOp.mapLoose R = LooseOp.lopLoose (Function.swap R) := (rfl)

@[simp]
theorem toLooseOp_mapCell {X Y Z W : RelDbl.{u}}
    {R : Loose X Y} {S : Loose Z W} {f : X ⟶ Z} {g : Y ⟶ W} (α : Cell R S f g) :
    toLooseOp.mapCell α = LooseOp.lopCell (swapCellEquiv α) :=
  LooseOp.cell_ext (Subsingleton.elim _ _)

/-- Transposing twice recovers every object, tight arrow, loose arrow, and cell of the loose
opposite of relations. -/
@[simp]
theorem fromLooseOp_comp_toLooseOp :
    fromLooseOp.comp toLooseOp = StrictPseudoDoubleFunctor.id (LooseOp RelDbl.{u}) := by
  apply StrictPseudoDoubleFunctor.comp_eq_id
  -- The tight functors insert and remove the wrapper; its eta law identifies the composite.
  · exact Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  · intro X Y R
    -- Double transposition computes to the original relation, including the loose wrapper.
    exact HEq.rfl
  · intro X Y Z W R S f g α
    exact heq_of_eq (LooseOp.cell_ext (Subsingleton.elim _ _))

/-- Transposing twice recovers every object, tight arrow, loose arrow, and cell of relations. -/
@[simp]
theorem toLooseOp_comp_fromLooseOp :
    toLooseOp.comp fromLooseOp = StrictPseudoDoubleFunctor.id RelDbl.{u} := by
  apply StrictPseudoDoubleFunctor.comp_eq_id
  -- On tight arrows the two wrapping functors compose definitionally to the identity.
  · exact Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  · intro X Y R
    -- Function.swap applied twice computes to the original relation.
    exact HEq.rfl
  · intro X Y Z W R S f g α
    exact heq_of_eq (Subsingleton.elim _ _)

/-- The strict double isomorphism from the loose opposite of relations to relations, given
by transposition and the identity on tight arrows. -/
def looseOpIso : PseudoDoubleIso (LooseOp RelDbl.{u}) RelDbl.{u} where
  hom := fromLooseOp
  inv := toLooseOp
  hom_inv_id := fromLooseOp_comp_toLooseOp
  inv_hom_id := toLooseOp_comp_fromLooseOp

@[simp]
theorem looseOpIso_hom : looseOpIso.hom = fromLooseOp.{u} := (rfl)

@[simp]
theorem looseOpIso_inv : looseOpIso.inv = toLooseOp.{u} := (rfl)

end TauCeti.RelDbl
