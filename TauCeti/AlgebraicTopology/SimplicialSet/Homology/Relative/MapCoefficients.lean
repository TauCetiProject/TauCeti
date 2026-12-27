/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

/-!
# Changing the category of coefficients of relative homology

Let `F : C ⥤ D` be an additive functor between preadditive categories which preserves coproducts,
and let `R : C`. Mathlib identifies the image under `F` of the simplicial chains of a simplicial set
with coefficients in `R` with the chains with coefficients in `F R`
(`SSet.chainComplexFunctorObjCompMapIso`). This file extends the identification to the relative
chains of a pair of simplicial sets
(`CategoryTheory.Functor.relativeChainComplexFunctorObjCompMapIso`).
These are the
cokernel of the chains of the subobject in the ambient chains, a cokernel which splits in each
degree and so is preserved by every additive functor. If `F` also preserves homology, for instance
if it is exact, it follows that `F` commutes with relative homology
(`CategoryTheory.Functor.relativeHomologyFunctorObjCompIso`):

`F (Hₙ(Y, X; R)) ≅ Hₙ(Y, X; F R)`, naturally in the pair.

The main example is restriction of scalars `ModuleCat S ⥤ ModuleCat R` along a ring homomorphism
`R →+* S`. The absolute statement for singular homology is
`CategoryTheory.Functor.singularHomologyFunctorObjCompIso`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w

open SSetPair

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasCoproducts.{w} C] (F : C ⥤ D) [F.Additive] (R : C)

/-- An additive functor `F` preserves the cokernel `C(Y, X; R)` of the map `C(X; R) ⟶ C(Y; R)` of
chain complexes of a pair `X ⟶ Y`, since this map splits in each degree. -/
def isColimitMapRelativeChainComplexπ (P : SSetPair.{w}) :
    IsColimit (CokernelCofork.ofπ ((F.mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ R))
      ((P.chainComplexShortComplex R).map (F.mapHomologicalComplex (.down ℕ))).zero) :=
  have := hasFiniteCoproducts_of_hasCoproducts.{w} C
  have : HasZeroObject C := hasZeroObject_of_hasInitial_object
  have : HasZeroObject D := F.hasZeroObject_of_additive
  HomologicalComplex.isColimitOfEval _ _ fun n ↦
    (CokernelCofork.isColimitMapCoconeEquiv _ _).symm
      ((chainComplexXSplitting R P n).map F).gIsCokernel

variable [HasCoproducts.{w} D] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]

/-- The component at a pair of `CategoryTheory.Functor.relativeChainComplexFunctorObjCompMapIso`:
the map of cokernels
induced by the identifications for the subobject and the ambient simplicial set. -/
private def chainComplexObjCompMapIso (P : SSetPair.{w}) :
    (F.mapHomologicalComplex (.down ℕ)).obj (P.chainComplex R) ≅ P.chainComplex (F.obj R) :=
  CokernelCofork.mapIsoOfIsColimit (isColimitMapRelativeChainComplexπ F R P)
    (P.isColimitCokernelCoforkChainComplex (F.obj R))
    (Arrow.isoMk ((SSet.chainComplexFunctorObjCompMapIso F R).app P.left)
      ((SSet.chainComplexFunctorObjCompMapIso F R).app P.right)
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality P.hom).symm)

private lemma map_chainComplexπ_comp_chainComplexObjCompMapIso_hom (P : SSetPair.{w}) :
    (F.mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ R) ≫
        (chainComplexObjCompMapIso F R P).hom =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.right ≫ P.chainComplexπ (F.obj R) :=
  CokernelCofork.π_mapOfIsColimit (P.cokernelCoforkChainComplex (F.obj R))
    (isColimitMapRelativeChainComplexπ F R P)
    (show Arrow.mk ((F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap P.hom R)) ≅
      Arrow.mk (SSet.chainComplexMap P.hom (F.obj R)) from
      Arrow.isoMk ((SSet.chainComplexFunctorObjCompMapIso F R).app P.left)
      ((SSet.chainComplexFunctorObjCompMapIso F R).app P.right)
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality P.hom).symm).hom

/-- **Relative chains commute with a coproduct-preserving functor of coefficients**: for an additive
functor `F : C ⥤ D` of preadditive categories preserving coproducts, the relative chain complex with
coefficients in `F R` is the image under `F` of the one with coefficients in `R`, naturally in the
pair of simplicial sets. It is the map induced on cokernels by the identification
`SSet.chainComplexFunctorObjCompMapIso` of the absolute chains
(`CategoryTheory.Functor.map_chainComplexπ_comp_relativeChainComplexFunctorObjCompMapIso_hom_app`).
-/
def relativeChainComplexFunctorObjCompMapIso :
    (chainComplexFunctor C).obj R ⋙ F.mapHomologicalComplex (.down ℕ) ≅
      (chainComplexFunctor D).obj (F.obj R) :=
  NatIso.ofComponents (chainComplexObjCompMapIso F R) fun {P P'} f ↦ by
    have : Epi ((F.mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ R)) :=
      Cofork.IsColimit.epi (isColimitMapRelativeChainComplexπ F R P)
    rw [← cancel_epi ((F.mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ R))]
    have h := (F.mapHomologicalComplex (.down ℕ)).congr_map (chainComplexπ_naturality R f)
    rw [Functor.map_comp, Functor.map_comp] at h
    refine ((reassoc_of% h) _).symm.trans ?_
    rw [map_chainComplexπ_comp_chainComplexObjCompMapIso_hom,
      reassoc_of% map_chainComplexπ_comp_chainComplexObjCompMapIso_hom F R P]
    refine (((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality_assoc f.right _).trans ?_)
    exact congrArg (_ ≫ ·) (chainComplexπ_naturality (F.obj R) f)

/-- The identification of `F (C(Y, X; R))` with `C(Y, X; F R)` is the one of `F (C(Y; R))` with
`C(Y; F R)` on the classes of the chains of the ambient simplicial set. -/
@[reassoc (attr := simp)]
lemma map_chainComplexπ_comp_relativeChainComplexFunctorObjCompMapIso_hom_app (P : SSetPair.{w}) :
    (F.mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ R) ≫
        (relativeChainComplexFunctorObjCompMapIso F R).hom.app P =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.right ≫ P.chainComplexπ (F.obj R) :=
  map_chainComplexπ_comp_chainComplexObjCompMapIso_hom F R P

variable [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology]

/-- **Relative homology commutes with an exact coproduct-preserving functor of coefficients**: for
an additive functor `F : C ⥤ D` of preadditive categories with homology, preserving coproducts and
homology, `F (Hₙ(Y, X; R)) ≅ Hₙ(Y, X; F R)`, naturally in the pair of simplicial sets. -/
def relativeHomologyFunctorObjCompIso (n : ℕ) :
    homologyFunctor R n ⋙ F ≅ homologyFunctor (F.obj R) n :=
  -- `homologyFunctor` is by definition relative chains followed by homology.
  show (chainComplexFunctor C).obj R ⋙ HomologicalComplex.homologyFunctor C (.down ℕ) n ⋙ F ≅
      (chainComplexFunctor D).obj (F.obj R) ⋙ HomologicalComplex.homologyFunctor D (.down ℕ) n from
    Functor.isoWhiskerLeft ((chainComplexFunctor C).obj R)
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).symm ≪≫
    Functor.isoWhiskerRight (relativeChainComplexFunctorObjCompMapIso F R)
      (HomologicalComplex.homologyFunctor D (.down ℕ) n)

/-- The component at a pair of `F (Hₙ(Y, X; R)) ≅ Hₙ(Y, X; F R)` is the comparison of the image of
the homology with the homology of the image complex, followed by the map induced by
`F (C(Y, X; R)) ≅ C(Y, X; F R)`. -/
lemma relativeHomologyFunctorObjCompIso_hom_app (n : ℕ) (P : SSetPair.{w}) :
    (relativeHomologyFunctorObjCompIso F R n).hom.app P =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app (P.chainComplex R) ≫
      HomologicalComplex.homologyMap ((relativeChainComplexFunctorObjCompMapIso F R).hom.app P) n :=
  (rfl)

/-- The inverse of `F (Hₙ(Y, X; R)) ≅ Hₙ(Y, X; F R)` at a pair is the map induced by
`C(Y, X; F R) ≅ F (C(Y, X; R))`, followed by the comparison of the homology of the image complex
with the image of the homology. -/
lemma relativeHomologyFunctorObjCompIso_inv_app (n : ℕ) (P : SSetPair.{w}) :
    (relativeHomologyFunctorObjCompIso F R n).inv.app P =
      HomologicalComplex.homologyMap ((relativeChainComplexFunctorObjCompMapIso F R).inv.app P) n ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app (P.chainComplex R) :=
  (rfl)

end CategoryTheory.Functor
