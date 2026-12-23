/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.Algebra.Homology.ModuleCat.ChangeOfRings

/-!
# Derived restriction of scalars

For modules over arbitrary rings, restriction along the identity induces the identity
on the derived category, compatibly with shifts. The comparison is the composite of
the map induced by identity restriction on modules and the derived identity comparison.

For an `R`-algebra `S`, derived restriction carries the stalk of an `S`-module to the
stalk of its underlying `R`-module in the same degree. When `S` is commutative and
the scalar adjunction counit is invertible at the module, termwise base change of
that stalk recovers the original stalk.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe u v w w'

namespace TauCeti

variable (R : Type u) [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- Restriction along the identity induces the identity on the derived category. -/
def restrictScalarsIdMapDerivedCategoryIso :
    (ModuleCat.restrictScalars.{v} (RingHom.id R)).mapDerivedCategory ≅ 𝟭 _ :=
  NatIso.mapDerivedCategory (ModuleCat.restrictScalarsId R) ≪≫ Functor.mapDerivedCategoryIdIso _

/-- Factorization of the restriction comparison on the entire derived category. -/
lemma restrictScalarsIdMapDerivedCategoryIso_eq :
    restrictScalarsIdMapDerivedCategoryIso.{u, v, w} R =
      NatIso.mapDerivedCategory (ModuleCat.restrictScalarsId R) ≪≫
        Functor.mapDerivedCategoryIdIso _ := (rfl)

/-- On a stalk the comparison is induced by the identity restriction of its module. -/
lemma restrictScalarsIdMapDerivedCategoryIso_hom_app_singleFunctor_obj
    (M : ModuleCat.{v} R) (i : ℤ) :
    (restrictScalarsIdMapDerivedCategoryIso R).hom.app ((singleFunctor _ i).obj M) =
      ((ModuleCat.restrictScalars (RingHom.id R)).mapDerivedCategorySingleFunctor i).hom.app M ≫
        (singleFunctor _ i).map ((ModuleCat.restrictScalarsId R).hom.app M) := by
  simp only [restrictScalarsIdMapDerivedCategoryIso_eq, Iso.trans_hom,
    NatIso.mapDerivedCategory_hom,
    NatTrans.comp_app, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj', Category.assoc,
    Iso.inv_hom_id_app, Functor.comp_obj, Functor.id_obj, Category.comp_id]
  -- The identity functor on modules acts definitionally on the target of the stalk map.
  rfl

/-- The identity comparison for derived restriction respects shifts. -/
instance restrictScalarsIdMapDerivedCategoryIso_commShift :
    NatTrans.CommShift (restrictScalarsIdMapDerivedCategoryIso.{u, v, w} R).hom ℤ := by
  rw [restrictScalarsIdMapDerivedCategoryIso_eq, Iso.trans_hom]
  infer_instance

end TauCeti

namespace ModuleCat

section

variable {S : Type*} [Ring S] (M : ModuleCat.{v} S) (R : Type*) [CommRing R]
  [Algebra R S] [Module R M] [IsScalarTower R S M] (i : ℤ)
  [HasDerivedCategory.{w} (ModuleCat.{v} R)] [HasDerivedCategory.{w'} (ModuleCat.{v} S)]

/-- Restriction of an `S`-stalk along the algebra map gives the underlying `R`-stalk. -/
def restrictScalarsMapDerivedCategorySingleIso :
    (restrictScalars (algebraMap R S)).mapDerivedCategory.obj ((singleFunctor _ i).obj M) ≅
      (singleFunctor _ i).obj (of R M) :=
  ((restrictScalars (algebraMap R S)).mapDerivedCategorySingleFunctor i).app M ≪≫
    (singleFunctor _ i).mapIso (restrictScalarsAlgebraMapIso (S := S) M)

/-- The restriction comparison acts by the underlying `R`-module identification. -/
lemma restrictScalarsMapDerivedCategorySingleIso_hom :
    (M.restrictScalarsMapDerivedCategorySingleIso R i).hom =
      ((restrictScalars (algebraMap R S)).mapDerivedCategorySingleFunctor i).hom.app M ≫
        (singleFunctor _ i).map (restrictScalarsAlgebraMapIso (S := S) M).hom := by
  simp [restrictScalarsMapDerivedCategorySingleIso]

end

open TauCeti

variable {S : Type u} [CommRing S] (M : ModuleCat.{u} S) (R : Type u) [CommRing R]
  [Algebra R S] [Module R M] [IsScalarTower R S M] (i : ℤ)
  [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  [IsIso ((extendRestrictScalarsAdj (algebraMap R S)).counit.app M)]

/-- If the scalar adjunction counit is invertible at `M`, termwise base change
of its underlying `R`-stalk recovers its `S`-stalk. -/
def complexBaseChangeSingleIso :
    Q.obj ((complexBaseChange (algebraMap R S)).obj
      ((HomologicalComplex.single _ (.up ℤ) i).obj (of R M))) ≅ (singleFunctor _ i).obj M :=
  let e := restrictScalarsAlgebraMapIso (R := R) (S := S) M
  Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
    (extendScalars (algebraMap R S)) (.up ℤ) i).app (of R M)) ≪≫
    ((singleFunctorIsoCompQ _ i).app _).symm ≪≫
    (singleFunctor _ i).mapIso ((extendScalars (algebraMap R S)).mapIso e.symm ≪≫
      asIso ((extendRestrictScalarsAdj (algebraMap R S)).counit.app M))

/-- The scalar adjunction counit induces the base change comparison on stalks. -/
lemma complexBaseChangeSingleIso_hom :
    (M.complexBaseChangeSingleIso R i).hom =
      Q.map ((HomologicalComplex.singleMapHomologicalComplex
        (extendScalars (algebraMap R S)) (.up ℤ) i).hom.app (of R M)) ≫
      (singleFunctor _ i).map ((extendScalars (algebraMap R S)).map
        (restrictScalarsAlgebraMapIso (R := R) (S := S) M).inv ≫
          (extendRestrictScalarsAdj (algebraMap R S)).counit.app M) := by
  simp [complexBaseChangeSingleIso, singleFunctorIsoCompQ_inv_app]

end ModuleCat
