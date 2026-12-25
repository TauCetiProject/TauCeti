/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Derived restriction of scalars

For modules over arbitrary rings, restriction along the identity induces the identity
on the derived category, compatibly with shifts. The comparison is the composite of
the map induced by identity restriction on modules and the derived identity comparison.

Let `S` be an algebra over a commutative ring `R`. If an `S`-module `M` has a compatible
`R`-action, derived restriction takes its stalk in degree `i` to the stalk of the
given `R`-module in degree `i`, naturally in `M`.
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
  NatIso.mapDerivedCategoryToId (ModuleCat.restrictScalarsId R)

/-- The derived comparison is induced by identity restriction on modules. -/
lemma restrictScalarsIdMapDerivedCategoryIso_def :
    restrictScalarsIdMapDerivedCategoryIso.{u, v, w} R =
      NatIso.mapDerivedCategoryToId (ModuleCat.restrictScalarsId R) := (rfl)

/-- On a stalk the comparison is induced by the identity restriction of its module. -/
lemma restrictScalarsIdMapDerivedCategoryIso_hom_app_singleFunctor_obj
    (M : ModuleCat.{v} R) (i : ℤ) :
    (restrictScalarsIdMapDerivedCategoryIso R).hom.app ((singleFunctor _ i).obj M) =
      ((ModuleCat.restrictScalars (RingHom.id R)).mapDerivedCategorySingleFunctor i).hom.app M ≫
        (singleFunctor _ i).map ((ModuleCat.restrictScalarsId R).hom.app M) := by
  rw [restrictScalarsIdMapDerivedCategoryIso_def]
  exact NatIso.mapDerivedCategoryToId_hom_app_singleFunctor_obj _ M i

/-- The identity comparison for derived restriction respects shifts. -/
instance restrictScalarsIdMapDerivedCategoryIso_commShift :
    NatTrans.CommShift (restrictScalarsIdMapDerivedCategoryIso.{u, v, w} R).hom ℤ := by
  rw [restrictScalarsIdMapDerivedCategoryIso_def]
  infer_instance

end TauCeti

namespace ModuleCat

variable {S : Type*} [Ring S] (M : ModuleCat.{v} S) (R : Type*) [CommRing R]
  [Algebra R S] [Module R M] [IsScalarTower R S M] (i : ℤ)
  [HasDerivedCategory.{w} (ModuleCat.{v} R)] [HasDerivedCategory.{w'} (ModuleCat.{v} S)]

/-- Restriction along the algebra map takes the stalk of `M` to the stalk of `M`
with its compatible `R`-action. -/
def restrictScalarsAlgebraMapMapDerivedCategorySingleIso :
    (restrictScalars (algebraMap R S)).mapDerivedCategory.obj ((singleFunctor _ i).obj M) ≅
      (singleFunctor _ i).obj (of R M) :=
  ((restrictScalars (algebraMap R S)).mapDerivedCategorySingleFunctor i).app M ≪≫
    (singleFunctor _ i).mapIso (restrictScalarsAlgebraMapIso (S := S) M)

/-- The restriction comparison acts by the underlying `R`-module identification. -/
@[simp]
lemma restrictScalarsAlgebraMapMapDerivedCategorySingleIso_hom :
    (M.restrictScalarsAlgebraMapMapDerivedCategorySingleIso R i).hom =
      ((restrictScalars (algebraMap R S)).mapDerivedCategorySingleFunctor i).hom.app M ≫
        (singleFunctor _ i).map (restrictScalarsAlgebraMapIso (S := S) M).hom := by
  simp [restrictScalarsAlgebraMapMapDerivedCategorySingleIso]

/-- The inverse comparison first returns to the module obtained by restriction of scalars. -/
@[simp]
lemma restrictScalarsAlgebraMapMapDerivedCategorySingleIso_inv :
    (M.restrictScalarsAlgebraMapMapDerivedCategorySingleIso R i).inv =
      (singleFunctor _ i).map (restrictScalarsAlgebraMapIso (S := S) M).inv ≫
        ((restrictScalars (algebraMap R S)).mapDerivedCategorySingleFunctor i).inv.app M := by
  simp [restrictScalarsAlgebraMapMapDerivedCategorySingleIso]

variable {M} in
/-- Under the stalk comparisons, derived restriction of a stalk map is the stalk map
of the underlying `R`-linear map. -/
@[reassoc]
lemma restrictScalarsAlgebraMapMapDerivedCategorySingleIso_hom_naturality
    {N : ModuleCat.{v} S} [Module R N] [IsScalarTower R S N] (f : M ⟶ N) :
    (restrictScalars (algebraMap R S)).mapDerivedCategory.map ((singleFunctor _ i).map f) ≫
        (N.restrictScalarsAlgebraMapMapDerivedCategorySingleIso R i).hom =
      (M.restrictScalarsAlgebraMapMapDerivedCategorySingleIso R i).hom ≫
        (singleFunctor _ i).map (ofHom (f.hom.restrictScalars R)) := by
  simp only [restrictScalarsAlgebraMapMapDerivedCategorySingleIso_hom, Category.assoc]
  rw [← Functor.comp_map, NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp,
    ← Functor.map_comp]
  apply congrArg (_ ≫ ·)
  apply congrArg ((singleFunctor (ModuleCat R) i).map)
  ext x
  -- Both restrictions leave the underlying function of f unchanged.
  exact (restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) N (f.hom x)).trans
    (congrArg f.hom (restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) M x).symm)

end ModuleCat
