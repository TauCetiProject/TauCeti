/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.CategoryTheory.Linear.Conj

/-!
# Endomorphism algebras in the derived category

When `R` is a commutative semiring and `C` is an `R`-linear abelian category equipped with
`R`-linear structures on `DerivedCategory C`, `DerivedCategory.Q`, and `DerivedCategory.Qh`, this
file compares direct descent of chain-level endomorphism algebras through `DerivedCategory.Q` with
descent through `HomotopyCategory.quotient` and `DerivedCategory.Qh` up to conjugation by
`quotientCompQhIso`
(`DerivedCategory.conjAlgEquiv_comp_Qh_mapEndAlgHom_comp_quotient_mapEndAlgHom`).
-/

public section

open CategoryTheory

universe t w v u

namespace DerivedCategory

/-- Descending a chain-level endomorphism through `HomotopyCategory.quotient` and then
`DerivedCategory.Qh` agrees with descending directly through `DerivedCategory.Q`, up to conjugation
by `quotientCompQhIso`. -/
theorem conjAlgEquiv_comp_Qh_mapEndAlgHom_comp_quotient_mapEndAlgHom (R : Type t) [CommSemiring R]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] [HasDerivedCategory.{w} C]
    [Linear R (DerivedCategory C)] [(Qh (C := C)).Linear R] [(Q (C := C)).Linear R]
    (K : CochainComplex C ℤ) :
    (((quotientCompQhIso C).app K).conjAlgEquiv R).toAlgHom.comp
      ((Qh.mapEndAlgHom R ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)).comp
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapEndAlgHom R K)) =
      Q.mapEndAlgHom R K := by
  ext f
  simp [Iso.conjAlgEquiv_apply, quotientCompQhIso_hom_naturality]

end DerivedCategory
