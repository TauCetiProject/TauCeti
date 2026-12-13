/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Preservation of companions and conjoints by pseudo double functors

For a pseudo double functor `F : PseudoDoubleFunctor D E`, `F.mapCompanion` and `F.mapConjoint` are
abbreviations for `F.toLax.mapCompanion` and `F.toLax.mapConjoint`, which agree with the oplax
preservation constructions `F.toOplax.mapCompanion` and `F.toOplax.mapConjoint`.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

/-! ### Pseudo double functors -/

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- For a pseudo double functor, the lax and oplax companion-preservation constructions agree. -/
theorem toLax_mapCompanion_eq_toOplax_mapCompanion (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.toLax.mapCompanion C = F.toOplax.mapCompanion C := by
  refine Companion.ext_of_unit rfl (heq_of_eq ?_)
  simp only [LaxDoubleFunctor.mapCompanion_unit, OplaxDoubleFunctor.mapCompanion_unit,
    toLax_mapUnit, toOplax_mapUnitIso, CellIso.symm_inv]
  -- `toLax` and `toOplax` share the same underlying `PrelaxDoubleFunctor` definitionally; the
  -- remaining frame equalities agree by proof irrelevance.
  rfl

/-- For a pseudo double functor, the lax and oplax conjoint-preservation constructions agree. -/
theorem toLax_mapConjoint_eq_toOplax_mapConjoint (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    F.toLax.mapConjoint C = F.toOplax.mapConjoint C := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  simp only [LaxDoubleFunctor.mapConjoint_unit, OplaxDoubleFunctor.mapConjoint_unit,
    toLax_mapUnit, toOplax_mapUnitIso, CellIso.symm_inv]
  -- `toLax` and `toOplax` share the same underlying `PrelaxDoubleFunctor` definitionally; the
  -- remaining frame equalities agree by proof irrelevance.
  rfl

/-- A pseudo double functor preserves companions of tight arrows (via `F.toLax`). -/
noncomputable abbrev mapCompanion (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) :=
  F.toLax.mapCompanion C

theorem mapCompanion_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.mapCompanion C = F.toOplax.mapCompanion C :=
  F.toLax_mapCompanion_eq_toOplax_mapCompanion C

/-- A pseudo double functor preserves conjoints of tight arrows (via `F.toLax`). -/
noncomputable abbrev mapConjoint (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) : Conjoint (F.map f) :=
  F.toLax.mapConjoint C

theorem mapConjoint_eq_toOplax (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    F.mapConjoint C = F.toOplax.mapConjoint C :=
  F.toLax_mapConjoint_eq_toOplax_mapConjoint C

end PseudoDoubleFunctor

end TauCeti
