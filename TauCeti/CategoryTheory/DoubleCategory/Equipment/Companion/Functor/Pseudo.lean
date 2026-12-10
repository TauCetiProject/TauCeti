/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Agreement of lax and oplax companion preservation on pseudo double functors

On a pseudo double functor `F`, the lax and oplax constructions of preserved companions and
conjoints coincide.

## Main declarations

* `TauCeti.PseudoDoubleFunctor.toLax_mapCompanion_eq_toOplax` and
  `TauCeti.PseudoDoubleFunctor.toLax_mapConjoint_eq_toOplax`: agreement of the lax and oplax
  constructions on pseudo double functors.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- For a pseudo double functor, the lax and oplax preserved companions coincide. -/
theorem toLax_mapCompanion_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.toLax.mapCompanion C = F.toOplax.mapCompanion C := by
  refine Companion.ext_of_unit rfl ?_
  rw [LaxDoubleFunctor.mapCompanion_unit, OplaxDoubleFunctor.mapCompanion_unit,
    toLax_mapUnit, toOplax_mapUnitIso, CellIso.symm_inv, toLax_mapCell, toOplax_mapCell]
  exact PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _

/-- For a pseudo double functor, the lax and oplax preserved conjoints coincide. -/
theorem toLax_mapConjoint_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    F.toLax.mapConjoint G = F.toOplax.mapConjoint G := by
  refine Conjoint.ext_of_unit rfl ?_
  rw [LaxDoubleFunctor.mapConjoint_unit, OplaxDoubleFunctor.mapConjoint_unit,
    toLax_mapUnit, toOplax_mapUnitIso, CellIso.symm_inv, toLax_mapCell, toOplax_mapCell]
  exact PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _

end PseudoDoubleFunctor

end TauCeti
