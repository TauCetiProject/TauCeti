/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff
public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Raising coefficients on `Ext` out of a closed class

For an exact functor `Φ` between abelian categories, the objects `M` at which `Φ` is bijective on
`TotalExt (M, L)` form a closed class
(`CategoryTheory.Abelian.TotalExt.isClosedClass_map_bijective`), and a fully faithful `Φ` is
bijective out of a projective object that it sends to a projective object
(`CategoryTheory.Abelian.TotalExt.map_bijective_of_projective`). For the functor `uliftCoeff`
raising the coefficients of functors to abelian groups to a higher universe, the free functors on
corepresentable functors are such projective objects, so raising is bijective on `TotalExt (M, L)`
for every `M` in the closed class they generate.

## Main results

* `CategoryTheory.Abelian.TotalExt.map_uliftCoeff_bijective`: raising coefficients is bijective out
  of every `M` in every closed class containing the free functors on corepresentable functors.
-/

public section

open CategoryTheory Limits

universe t t' w s v u

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{s})]
  [HasExt.{t'} (C ⥤ AddCommGrpCat.{max s w})]

/-- Raising coefficients is bijective on `TotalExt (M, L)` for every `M` in every closed class that
contains the free functors on corepresentable functors. -/
theorem map_uliftCoeff_bijective (L : C ⥤ AddCommGrpCat.{s}) {M : C ⥤ AddCommGrpCat.{s}}
    (hM : ∀ (P : ObjectProperty (C ⥤ AddCommGrpCat.{s})) [P.IsClosedClass],
      (∀ Y : C ⥤ Type s, Y.IsCorepresentable → P (Y ⋙ AddCommGrpCat.free)) → P M) :
    Function.Bijective (map (Functor.uliftCoeff.{w} C) (X := M) (Y := L)) :=
  hM (fun M ↦ Function.Bijective (map (Functor.uliftCoeff.{w} C) (X := M) (Y := L)))
    fun Y _ ↦
      have : Projective ((Functor.uliftCoeff.{w} C).obj (Y ⋙ AddCommGrpCat.free)) :=
        Projective.of_iso (Functor.uliftCoeffFreeIso Y).symm inferInstance
      map_bijective_of_projective _

end CategoryTheory.Abelian.TotalExt
