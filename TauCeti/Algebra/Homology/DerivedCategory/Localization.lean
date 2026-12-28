/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import TauCeti.CategoryTheory.Functor.Derived.LeftDerived.Precomp

/-!
# The derived category as a localization of cochain complexes through the homotopy category

For an abelian category `C`, the quotient functor from cochain complexes to the homotopy category
followed by `DerivedCategory.Qh` is a localization functor for the quasi-isomorphisms of cochain
complexes (`DerivedCategory.isLocalization_quotient_comp_Qh`), since it is isomorphic to
`DerivedCategory.Q` by `DerivedCategory.quotientCompQhIso`.

Mathlib states this instance for `HomologicalComplexUpToQuasiIso.Qh`, which instance search does
not find for `DerivedCategory.Qh`.

Consequently a left derived functor on the homotopy category, with respect to `DerivedCategory.Qh`,
is also a left derived functor on cochain complexes, along the quotient functor followed by
`DerivedCategory.Qh` (`CategoryTheory.Functor.isLeftDerivedFunctor_precomp_quotient`).
-/

public section

open CategoryTheory

namespace DerivedCategory

variable (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The quotient functor to the homotopy category followed by `DerivedCategory.Qh` is a
localization functor for the quasi-isomorphisms of cochain complexes. -/
instance isLocalization_quotient_comp_Qh :
    (HomotopyCategory.quotient C (.up ℤ) ⋙ Qh).IsLocalization
      (HomologicalComplex.quasiIso C (.up ℤ)) :=
  Functor.IsLocalization.of_iso _ (quotientCompQhIso C).symm

end DerivedCategory

namespace CategoryTheory.Functor

variable {C H : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [Category* H]
  {F : HomotopyCategory C (.up ℤ) ⥤ H} {LF : DerivedCategory C ⥤ H}
  (α : DerivedCategory.Qh ⋙ LF ⟶ F)

/-- A left derived functor on the homotopy category, with respect to `DerivedCategory.Qh`, is also
a left derived functor on cochain complexes, along the quotient functor to the homotopy category
followed by `DerivedCategory.Qh`. -/
lemma isLeftDerivedFunctor_precomp_quotient
    [LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ))] :
    LF.IsLeftDerivedFunctor
      ((associator _ _ _).hom ≫ whiskerLeft (HomotopyCategory.quotient _ _) α)
      (HomologicalComplex.quasiIso C (.up ℤ)) :=
  (isLeftDerivedFunctor_iff_precomp_of_isLocalization (HomotopyCategory.quotient _ _)
    (HomologicalComplex.homotopyEquivalences _ _) (HomotopyCategory.quasiIso _ _) _ _).1
    inferInstance

end CategoryTheory.Functor
