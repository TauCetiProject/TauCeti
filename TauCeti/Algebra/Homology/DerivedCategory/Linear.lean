/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.CategoryTheory.Linear.Conj
public import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.Algebra.Homology.Linear

/-!
# Linearity of derived cohomology functors

When `R` is a ring and `C` is an `R`-linear abelian category,
`Mathlib.Algebra.Homology.DerivedCategory.Linear` equips `DerivedCategory C` with an `R`-linear
structure for which `DerivedCategory.Q` and `DerivedCategory.Qh` are `R`-linear, while
`TauCeti.Algebra.Homology.Linear` makes the cohomology functors on cochain complexes `R`-linear.

This file descends that linearity across localization via Mathlib's
`CategoryTheory.Localization.functor_linear_iff`, showing that
`DerivedCategory.homologyFunctor C n : DerivedCategory C ⥤ C` is `R`-linear for every integer `n`,
and compares direct endomorphism descent through `DerivedCategory.Q` with descent through
`HomotopyCategory.quotient` and `DerivedCategory.Qh` up to conjugation by `quotientCompQhIso`
(`DerivedCategory.conjAlgEquiv_comp_Qh_mapEndAlgHom_comp_quotient_mapEndAlgHom`).

When `R` is a commutative ring, this allows endomorphisms in `DerivedCategory C` to induce
`R`-algebra homomorphisms on cohomology endomorphism algebras via
`CategoryTheory.Functor.mapEndAlgHom` (used in
`TauCeti.Algebra.Homology.DerivedCategory.CohomologyAction`).
-/

public section

open CategoryTheory

universe t w v u

namespace DerivedCategory

variable (R : Type t) [Ring R] (C : Type u) [Category.{v} C] [Abelian C] [Linear R C]
  [HasDerivedCategory.{w} C]

/-- The `n`-th cohomology functor on the derived category of an `R`-linear abelian category is
`R`-linear. -/
instance (n : ℤ) : (homologyFunctor C n).Linear R := by
  have : Localization.Lifting Q (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) n) (homologyFunctor C n) :=
    ⟨homologyFunctorFactors C n⟩
  exact (Localization.functor_linear_iff Q
    (HomologicalComplex.quasiIso C (.up ℤ)) R
    (HomologicalComplex.homologyFunctor C (.up ℤ) n) (homologyFunctor C n)).mp inferInstance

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
