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

/-- A pseudo double functor preserves companions of tight arrows (via `F.toLax`). -/
noncomputable abbrev mapCompanion (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) : Companion (F.map f) :=
  F.toLax.mapCompanion C

/-- For a pseudo double functor, `F.mapCompanion C` (defined via `F.toLax`) agrees with the
oplax construction `F.toOplax.mapCompanion C`. -/
theorem mapCompanion_eq_toOplax_mapCompanion (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Companion f) :
    F.mapCompanion C = F.toOplax.mapCompanion C := by
  refine Companion.ext_of_unit
    (eq_of_heq (congr_arg_heq (fun K : PrelaxDoubleFunctor D E => K.mapLoose C.loose)
      (F.toLax_toPrelaxDoubleFunctor.trans F.toOplax_toPrelaxDoubleFunctor.symm))) ?_
  simp only [mapCompanion, LaxDoubleFunctor.mapCompanion_unit,
    OplaxDoubleFunctor.mapCompanion_unit, toLax_mapUnit, toOplax_mapUnitIso,
    CellIso.symm_inv]
  exact PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl HEq.rfl
    (congr_arg_heq (fun K : PrelaxDoubleFunctor D E => K.mapCell C.unit)
      (F.toLax_toPrelaxDoubleFunctor.trans F.toOplax_toPrelaxDoubleFunctor.symm))
    _ _ _ _

/-- A pseudo double functor preserves conjoints of tight arrows (via `F.toLax`). -/
noncomputable abbrev mapConjoint (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) : Conjoint (F.map f) :=
  F.toLax.mapConjoint C

/-- For a pseudo double functor, `F.mapConjoint C` (defined via `F.toLax`) agrees with the
oplax construction `F.toOplax.mapConjoint C`. -/
theorem mapConjoint_eq_toOplax_mapConjoint (F : PseudoDoubleFunctor D E)
    {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    F.mapConjoint C = F.toOplax.mapConjoint C := by
  refine Conjoint.ext_of_unit
    (eq_of_heq (congr_arg_heq (fun K : PrelaxDoubleFunctor D E => K.mapLoose C.loose)
      (F.toLax_toPrelaxDoubleFunctor.trans F.toOplax_toPrelaxDoubleFunctor.symm))) ?_
  simp only [mapConjoint, LaxDoubleFunctor.mapConjoint_unit,
    OplaxDoubleFunctor.mapConjoint_unit, toLax_mapUnit, toOplax_mapUnitIso,
    CellIso.symm_inv]
  exact PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl HEq.rfl
    (congr_arg_heq (fun K : PrelaxDoubleFunctor D E => K.mapCell C.unit)
      (F.toLax_toPrelaxDoubleFunctor.trans F.toOplax_toPrelaxDoubleFunctor.symm))
    _ _ _ _

end PseudoDoubleFunctor

end TauCeti
