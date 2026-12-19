/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.CategoryTheory.Abelian.SerreClass.BoundedTorsion

/-!
# Sheaves in the Serre localization at bounded torsion

`CategoryTheory.Sheaf.isZero_obj_iff_exists_nonzero_nsmul_eq_zero` combines the sectionwise bounded
torsion criterion with `ObjectProperty.SerreClassLocalization.isZero_obj_iff` to detect
zero objects in the isogeny category of sheaves of abelian groups.
-/

public section

namespace CategoryTheory.Sheaf

open Limits ObjectProperty

universe w

/-- Under localization at the Serre class `isBoundedTorsion`, a sheaf of abelian groups
maps to zero exactly when a single nonzero natural number annihilates all its sections. -/
theorem isZero_obj_iff_exists_nonzero_nsmul_eq_zero {C : Type*} [Category* C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{w}]
    (F : Sheaf J AddCommGrpCat.{w}) {D : Type*} [Category* D]
    (L : Sheaf J AddCommGrpCat.{w} ⥤ D)
    [L.IsLocalization (isBoundedTorsion (Sheaf J AddCommGrpCat.{w})).isoModSerre] :
    IsZero (L.obj F) ↔ ∃ e : ℕ, e ≠ 0 ∧ ∀ U (x : F.obj.obj U), e • x = 0 := by
  let P := isBoundedTorsion (Sheaf J AddCommGrpCat.{w})
  let : Preadditive D := Localization.preadditive L P.isoModSerre
  let : L.Additive := Localization.functor_additive L P.isoModSerre
  have hzero : IsZero (L.obj F) ↔ P F := SerreClassLocalization.isZero_obj_iff L P F
  exact hzero.trans (prop_isBoundedTorsion_iff F)

end CategoryTheory.Sheaf
