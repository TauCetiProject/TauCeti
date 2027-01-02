/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.StupidFiltration
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.Coyoneda
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology

/-!
# The filtration of hypercohomology by brutal truncations

Let `K` be a cochain complex of abelian sheaves on a site. Its hypercohomology `ℍ^n(K)`
(`TauCeti.CategoryTheory.hypercohomology`) is the group of morphisms `ℤ[0] ⟶ K[n]` in the derived
category, through Mathlib's tautological shift sequence on `preadditiveCoyoneda`. So the filtration
by brutal truncations `DerivedCategory.homStupidFiltration` for `Z = ℤ[0]` is a filtration of
`ℍ^n(K)`: `TauCeti.CategoryTheory.mem_homStupidFiltration_iff_hypercohomology` identifies its
`p`-th piece with the image of the map `ℍ^n(σ^{≥ p} K) ⟶ ℍ^n(K)` induced by the inclusion of the
brutal truncation `σ^{≥ p} K`. For the de Rham complex `Ω^•` of a complex manifold, this image is
the Hodge filtration `F^p`, the image of the hypercohomology of `Ω^{≥ p}`.

The general results of `TauCeti.Algebra.Homology.DerivedCategory.StupidFiltration` apply as they
stand: the filtration is decreasing, it is everything for `p ≤ q` when `K` vanishes in degrees
`< q`, and since `ℤ[0]` lies in degree `0` it vanishes for `p > n` with no condition on `K`
(`DerivedCategory.homStupidFiltration_singleFunctor_eq_bot`).

## References

Adapted from `hodgeFiltration` in
[HodgeConjecture, Filtration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean),
which defines the Hodge filtration as this image for the holomorphic de Rham complex on the
complex points of a smooth complex variety.
-/

public section

open CategoryTheory DerivedCategory

universe u v w

namespace TauCeti.CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]

/-- A class of `ℍ^n(K)` lies in the `p`-th piece of the filtration by brutal truncations of
`Hom(ℤ[0], K[n])` exactly when it is in the image of the map `ℍ^n(σ^{≥ p} K) ⟶ ℍ^n(K)` induced by
the inclusion of the brutal truncation `σ^{≥ p} K`. -/
theorem mem_homStupidFiltration_iff_hypercohomology
    {K : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ} {p n : ℤ}
    (x : ((hypercohomology (J := J)).shift n).obj (Q.obj K)) :
    x ∈ homStupidFiltration ((singleFunctor _ 0).obj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))) K p n ↔
      ∃ y, ((hypercohomology (J := J)).shift n).map
        (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p))) y = x :=
  -- `hypercohomology` is `preadditiveCoyoneda` with Mathlib's tautological shift sequence: a class
  -- of `ℍ^n(K)` is a morphism `ℤ[0] ⟶ K⟦n⟧`, and the map induced by `g` is `· ≫ g⟦n⟧'`, as in
  -- Mathlib's `preadditiveCoyoneda_homologySequenceδ_apply`
  mem_homStupidFiltration

end TauCeti.CategoryTheory

/-! ## Module-valued hypercohomology

For a site object (U), the functor of shifted morphisms from the free module sheaf
on (U) gives hypercohomology with values in modules. Its restriction to sheaves in degree
zero agrees with Ext, and the filtration is the image of brutal truncation.
The construction is adapted from
[HodgeConjecture, Filtration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean).
-/

open TauCeti.CategoryTheory Opposite

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Type v) [CommRing R]
  [HasSheafify J (ModuleCat.{v} R)]
  [HasDerivedCategory.{w} (Sheaf J (ModuleCat.{v} R))]

/-- Degree-`n` hypercohomology over `U`, valued in `R`-modules. -/
noncomputable def moduleHypercohomology (U : C) (n : ℤ) :
    DerivedCategory (Sheaf J (ModuleCat.{v} R)) ⥤ ModuleCat.{w} R :=
  shiftFunctor _ n ⋙ (linearCoyoneda R _).obj
    (op ((singleFunctor _ 0).obj ((freeModuleYonedaSheafFunctor J R).obj U)))

instance (U : C) (n : ℤ) : (J.moduleHypercohomology R U n).Additive :=
  inferInstanceAs (Functor.Additive
    (shiftFunctor _ n ⋙ (linearCoyoneda R _).obj
      (op ((singleFunctor _ 0).obj ((freeModuleYonedaSheafFunctor J R).obj U)))))

instance (U : C) (n : ℤ) : (J.moduleHypercohomology R U n).Linear R :=
  inferInstanceAs (Functor.Linear R
    (shiftFunctor _ n ⋙ (linearCoyoneda R _).obj
      (op ((singleFunctor _ 0).obj ((freeModuleYonedaSheafFunctor J R).obj U)))))

/-- Hypercohomology is the module of shifted morphisms from the free sheaf. -/
lemma moduleHypercohomology_obj (U : C) (n : ℤ)
    (K : DerivedCategory (Sheaf J (ModuleCat.{v} R))) :
    (J.moduleHypercohomology R U n).obj K =
      ModuleCat.of R (((singleFunctor _ 0).obj ((freeModuleYonedaSheafFunctor J R).obj U)) ⟶
        K⟦n⟧) := (rfl)

/-- The module of hypercohomology classes, identified with shifted morphisms. -/
noncomputable def moduleHypercohomologyObjIso (U : C) (n : ℤ)
    (K : DerivedCategory (Sheaf J (ModuleCat.{v} R))) :
    (J.moduleHypercohomology R U n).obj K ≅
      ModuleCat.of R (((singleFunctor _ 0).obj ((freeModuleYonedaSheafFunctor J R).obj U)) ⟶
        K⟦n⟧) := eqToIso (J.moduleHypercohomology_obj R U n K)

/-- The induced map on classes is postcomposition with the shifted morphism. -/
@[simp]
lemma moduleHypercohomology_map_apply (U : C) (n : ℤ)
    {K L : DerivedCategory (Sheaf J (ModuleCat.{v} R))} (f : K ⟶ L)
    (x : (J.moduleHypercohomology R U n).obj K) :
    (J.moduleHypercohomology R U n).map f x =
      (J.moduleHypercohomologyObjIso R U n L).inv
        ((J.moduleHypercohomologyObjIso R U n K).hom x ≫ f⟦n⟧') := (rfl)

section Ext

variable [HasExt.{w} (Sheaf J (ModuleCat.{v} R))]

/-- On a sheaf placed in degree zero, hypercohomology is the module of Ext classes. -/
noncomputable def singleFunctorCompModuleHypercohomologyIso (U : C) (n : ℕ) :
    Abelian.linearExtFunctorObj R ((freeModuleYonedaSheafFunctor J R).obj U) n ≅
      singleFunctor (Sheaf J (ModuleCat.{v} R)) 0 ⋙ J.moduleHypercohomology R U n :=
  Abelian.linearExtFunctorObjIsoShiftLinearCoyoneda R
    ((freeModuleYonedaSheafFunctor J R).obj U) n

/-- The comparison sends an Ext class to its shifted morphism. -/
lemma singleFunctorCompModuleHypercohomologyIso_hom_app_apply (U : C) (n : ℕ)
    {F : Sheaf J (ModuleCat.{v} R)}
    (x : Abelian.Ext ((freeModuleYonedaSheafFunctor J R).obj U) F n) :
    (J.moduleHypercohomologyObjIso R U n ((singleFunctor _ 0).obj F)).hom
      ((J.singleFunctorCompModuleHypercohomologyIso R U n).hom.app F x) = x.hom :=
  Abelian.linearExtFunctorObjIsoShiftLinearCoyoneda_hom_app_apply R _ n x

end Ext

/-- Degree-zero hypercohomology on a sheaf in degree zero is its module of sections over `U`. -/
noncomputable def moduleHypercohomologySingleSectionsEquiv (U : C)
    (F : Sheaf J (ModuleCat.{v} R)) :
    (J.moduleHypercohomology R U 0).obj ((singleFunctor (Sheaf J (ModuleCat.{v} R)) 0).obj F) ≃ₗ[R]
      F.obj.obj (op U) := by
  let := hasExt_of_hasDerivedCategory (Sheaf J (ModuleCat.{v} R))
  exact (Abelian.Ext.homLinearEquiv (R := R)
    (X := (freeModuleYonedaSheafFunctor J R).obj U) (Y := F) (n := 0)).symm.trans <|
      (Abelian.Ext.linearEquiv₀ (R := R)).trans (freeModuleYonedaSheafSectionsEquiv J R U F)

section ExtClasses

variable [HasExt.{w} (Sheaf J (ModuleCat.{v} R))]

/-- On an Ext class, the degree-zero comparison is the free-sheaf sections equivalence. -/
@[simp]
lemma moduleHypercohomologySingleSectionsEquiv_hom (U : C)
    {F : Sheaf J (ModuleCat.{v} R)}
    (x : Abelian.Ext ((freeModuleYonedaSheafFunctor J R).obj U) F 0) :
    J.moduleHypercohomologySingleSectionsEquiv R U F
      ((J.moduleHypercohomologyObjIso R U 0 ((singleFunctor _ 0).obj F)).inv x.hom) =
      freeModuleYonedaSheafSectionsEquiv J R U F (Abelian.Ext.linearEquiv₀ (R := R) x) := by
  change freeModuleYonedaSheafSectionsEquiv J R U F
    (Abelian.Ext.linearEquiv₀ (R := R) ((Abelian.Ext.homLinearEquiv (R := R)
      (X := (freeModuleYonedaSheafFunctor J R).obj U)
      (Y := F) (n := 0)).symm x.hom)) = _
  rw [show x.hom = Abelian.Ext.homLinearEquiv (R := R) x from rfl,
    LinearEquiv.symm_apply_apply]

end ExtClasses

/-- The degree-zero sections equivalence is natural in the coefficient sheaf. -/
lemma moduleHypercohomologySingleSectionsEquiv_naturality (U : C)
    {F G : Sheaf J (ModuleCat.{v} R)} (f : F ⟶ G)
    (x : (J.moduleHypercohomology R U 0).obj ((singleFunctor _ 0).obj F)) :
    J.moduleHypercohomologySingleSectionsEquiv R U G
        ((J.moduleHypercohomology R U 0).map ((singleFunctor _ 0).map f) x) =
      f.hom.app (op U) (J.moduleHypercohomologySingleSectionsEquiv R U F x) := by
  let := hasExt_of_hasDerivedCategory (Sheaf J (ModuleCat.{v} R))
  obtain ⟨y, rfl⟩ := (Abelian.Ext.homLinearEquiv (R := R)
    (X := (freeModuleYonedaSheafFunctor J R).obj U) (Y := F) (n := 0)).surjective x
  change J.moduleHypercohomologySingleSectionsEquiv R U G
    (y.hom ≫ ((singleFunctor _ 0).map f)⟦(0 : ℤ)⟧') = _
  erw [Abelian.Ext.hom_comp_singleFunctor_map_shift y f]
  erw [moduleHypercohomologySingleSectionsEquiv_hom]
  have hy : Abelian.Ext.linearEquiv₀ (R := R) (y.comp (Abelian.Ext.mk₀ f) (add_zero 0)) =
      Abelian.Ext.linearEquiv₀ (R := R) y ≫ f := by
    apply (Abelian.Ext.linearEquiv₀ (R := R)).symm.injective
    simp only [LinearEquiv.symm_apply_apply, Abelian.Ext.linearEquiv₀_symm_apply]
    conv_lhs => rw [← Abelian.Ext.mk₀_linearEquiv₀_apply (R := R) y]
    rw [Abelian.Ext.mk₀_comp_mk₀]
  rw [hy]
  change _ = f.hom.app (op U)
    (J.moduleHypercohomologySingleSectionsEquiv R U F y.hom)
  erw [moduleHypercohomologySingleSectionsEquiv_hom]
  exact freeModuleYonedaSheafSectionsEquiv_naturality_right J R
    (Abelian.Ext.linearEquiv₀ (R := R) y) f

/-- The filtration step is the image on cohomology of the inclusion of the brutal truncation. -/
lemma mem_moduleHypercohomologyFiltration_iff (U : C)
    (K : CochainComplex (Sheaf J (ModuleCat.{v} R)) ℤ) (p n : ℤ)
    (x : (J.moduleHypercohomology R U n).obj (Q.obj K)) :
    (J.moduleHypercohomologyObjIso R U n (Q.obj K)).hom x ∈ homStupidFiltrationSubmodule R
        ((singleFunctor _ 0).obj ((freeModuleYonedaSheafFunctor J R).obj U)) K p n ↔
      ∃ y : (J.moduleHypercohomology R U n).obj
          (Q.obj (K.stupidTrunc (ComplexShape.embeddingUpIntGE p))),
        (J.moduleHypercohomology R U n).map
          (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p))) y = x := by
  erw [← Submodule.mem_toAddSubgroup, homStupidFiltrationSubmodule_toAddSubgroup]
  exact mem_homStupidFiltration

end CategoryTheory.GrothendieckTopology
