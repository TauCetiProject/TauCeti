/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The derived category as a localization of cochain complexes through the homotopy category

For an abelian category `C`, the quotient functor from cochain complexes to the homotopy category
followed by `DerivedCategory.Qh` is a localization functor for the quasi-isomorphisms of cochain
complexes (`DerivedCategory.isLocalization_quotient_comp_Qh`), since it is isomorphic to
`DerivedCategory.Q` by `DerivedCategory.quotientCompQhIso`.

Mathlib states this instance for `HomologicalComplexUpToQuasiIso.Qh`, which instance search does
not find for `DerivedCategory.Qh`.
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
