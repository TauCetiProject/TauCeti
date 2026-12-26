/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Conservative
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Invertibility of units and counits in quasicategories

Invertibility of either adjunction 2-cell can be checked after passing to the
adjunction of homotopy categories.
-/

public section

open CategoryTheory SSet QCat Simplicial

universe u

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

private theorem isIso_transport_iff {A : Type*} [Category* A] {a b c d : A}
    (f : b ⟶ c) (h : a = b) (k : c = d) :
    IsIso f ↔ IsIso (eqToHom h ≫ f ≫ eqToHom k) := by
  rw [isIso_comp_left_iff, isIso_comp_right_iff]

/-- Invertibility of the unit is detected on homotopy categories. -/
theorem isIso_unit_iff : IsIso adj.unit ↔ IsIso adj.mapHomotopyCategory.unit := by
  erw [isIso_iff_homotopyCategoryMap₂, mapHomotopyCategory_unit]
  exact isIso_transport_iff _ _ _

/-- Invertibility of the counit is detected on homotopy categories. -/
theorem isIso_counit_iff : IsIso adj.counit ↔ IsIso adj.mapHomotopyCategory.counit := by
  erw [isIso_iff_homotopyCategoryMap₂, mapHomotopyCategory_counit]
  exact isIso_transport_iff _ _ _

/-- A fully faithful left adjoint has invertible unit as a 2-cell. -/
theorem isIso_unit_of_isFullyFaithful [SSet.IsFullyFaithful F.hom] : IsIso adj.unit :=
  adj.isIso_unit_iff.2
    (CategoryTheory.Adjunction.unit_isIso_of_L_fully_faithful adj.mapHomotopyCategory)

/-- A fully faithful right adjoint has invertible counit as a 2-cell. -/
theorem isIso_counit_of_isFullyFaithful [SSet.IsFullyFaithful G.hom] : IsIso adj.counit :=
  adj.isIso_counit_iff.2
    (CategoryTheory.Adjunction.counit_isIso_of_R_fully_faithful adj.mapHomotopyCategory)

end CategoryTheory.Bicategory.Adjunction
