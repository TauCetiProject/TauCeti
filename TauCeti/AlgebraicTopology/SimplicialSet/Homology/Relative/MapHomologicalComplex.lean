/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import TauCeti.Algebra.Homology.HomologicalComplex.MapHomologyFunctorIso
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Relative chains and homology under a functor of the coefficient category

Let `F : C ⥤ D` be an additive functor between abelian categories which preserves coproducts.
Applying `F` to the relative chain complex of a pair `P` of simplicial sets with coefficients in
`R` gives the relative chain complex of `P` with coefficients in `F.obj R`. This is the relative
form of Mathlib's `SSet.chainComplexFunctorObjCompMapIso`. If `F` is moreover exact, the same holds
for relative homology.

## Main definitions

* `SSetPair.chainComplexObjCompMapIso`: the comparison of relative chain complexes.
* `SSetPair.homologyObjCompIso`: the comparison of relative homology, natural in the pair
  (`SSetPair.map_homologyMap_comp_homologyObjCompIso_hom`) and compatible with the maps from
  absolute homology (`SSetPair.map_homologyπ_comp_homologyObjCompIso_hom`).
* `SSetPair.isZero_homology_obj_iff`: vanishing, for a faithful functor.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v v' u u'

namespace SSetPair

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C)

/-- The image under `F` of the cokernel cofork of relative chains is a colimit: in each degree the
relative chains are the cokernel of a split monomorphism. -/
private def isColimitMapCokernelCoforkChainComplex (P : SSetPair.{w}) :
    IsColimit ((P.cokernelCoforkChainComplex R).map (F.mapHomologicalComplex (.down ℕ))) :=
  HomologicalComplex.isColimitOfEval _ _ fun n ↦
    (CokernelCofork.isColimitMapCoconeEquiv _ (HomologicalComplex.eval D (.down ℕ) n)).symm
      ((P.chainComplexXSplitting R n).map F).gIsCokernel

/-- Applying `F` to the relative chain complex of a pair with coefficients in `R` gives the
relative chain complex with coefficients in `F.obj R`. -/
def chainComplexObjCompMapIso (P : SSetPair.{w}) :
    (F.mapHomologicalComplex (.down ℕ)).obj (P.chainComplex R) ≅ P.chainComplex (F.obj R) :=
  IsColimit.coconePointsIsoOfNatIso (isColimitMapCokernelCoforkChainComplex F R P)
    (P.isColimitCokernelCoforkChainComplex (F.obj R))
    (parallelPair.ext ((SSet.chainComplexFunctorObjCompMapIso F R).app P.left)
      ((SSet.chainComplexFunctorObjCompMapIso F R).app P.right)
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality P.hom) (by simp))

/-- The comparison of relative chain complexes is induced by the comparison of absolute ones. -/
@[reassoc (attr := simp)]
lemma map_chainComplexπ_comp_chainComplexObjCompMapIso_hom (P : SSetPair.{w}) :
    (F.mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ R) ≫
        (P.chainComplexObjCompMapIso F R).hom =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.right ≫ P.chainComplexπ (F.obj R) :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimitMapCokernelCoforkChainComplex F R P)
    (P.isColimitCokernelCoforkChainComplex (F.obj R)) _ WalkingParallelPair.one

/-- The comparison of relative chain complexes is natural in the pair. -/
@[reassoc]
lemma map_chainComplexMap_comp_chainComplexObjCompMapIso_hom {P P' : SSetPair.{w}} (f : P ⟶ P') :
    (F.mapHomologicalComplex (.down ℕ)).map (chainComplexMap f R) ≫
        (P'.chainComplexObjCompMapIso F R).hom =
      (P.chainComplexObjCompMapIso F R).hom ≫ chainComplexMap f (F.obj R) := by
  have : Epi ((F.mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ R)) :=
    Cofork.IsColimit.epi (isColimitMapCokernelCoforkChainComplex F R P)
  refine (cancel_epi ((F.mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ R))).1 ?_
  rw [← Functor.map_comp_assoc, ← chainComplexπ_naturality, Functor.map_comp_assoc,
    map_chainComplexπ_comp_chainComplexObjCompMapIso_hom,
    map_chainComplexπ_comp_chainComplexObjCompMapIso_hom_assoc]
  have h : (F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap f.right R) ≫
        (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P'.right =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.right ≫
        SSet.chainComplexMap f.right (F.obj R) :=
    (SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality f.right
  rw [reassoc_of% h, chainComplexπ_naturality (F.obj R) f]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Applying `F` to the relative homology of a pair with coefficients in `R` gives the relative
homology with coefficients in `F.obj R`. -/
def homologyObjCompIso (P : SSetPair.{w}) (n : ℕ) :
    F.obj (P.homology R n) ≅ P.homology (F.obj R) n :=
  ((F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).app (P.chainComplex R)).symm ≪≫
    (HomologicalComplex.homologyFunctor D (.down ℕ) n).mapIso (P.chainComplexObjCompMapIso F R)

/-- The comparison of relative homology is induced by the comparison of relative chain
complexes. -/
lemma homologyObjCompIso_hom (P : SSetPair.{w}) (n : ℕ) :
    (P.homologyObjCompIso F R n).hom =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app (P.chainComplex R) ≫
        HomologicalComplex.homologyMap (P.chainComplexObjCompMapIso F R).hom n :=
  (rfl)

/-- The inverse comparison of relative homology is induced by the inverse comparison of relative
chain complexes. -/
lemma homologyObjCompIso_inv (P : SSetPair.{w}) (n : ℕ) :
    (P.homologyObjCompIso F R n).inv =
      HomologicalComplex.homologyMap (P.chainComplexObjCompMapIso F R).inv n ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app (P.chainComplex R) :=
  (rfl)

/-- The comparison of relative homology is natural in the pair. -/
@[reassoc]
lemma map_homologyMap_comp_homologyObjCompIso_hom {P P' : SSetPair.{w}} (f : P ⟶ P') (n : ℕ) :
    F.map (SSetPair.homologyMap f R n) ≫ (P'.homologyObjCompIso F R n).hom =
      (P.homologyObjCompIso F R n).hom ≫ SSetPair.homologyMap f (F.obj R) n := by
  rw [homologyObjCompIso_hom, homologyObjCompIso_hom, Category.assoc]
  exact F.map_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_inv _ _ _ _
    (map_chainComplexMap_comp_chainComplexObjCompMapIso_hom F R f) n

/-- The comparison of relative homology is compatible with the maps from the homology of the
ambient simplicial sets. -/
@[reassoc]
lemma map_homologyπ_comp_homologyObjCompIso_hom (P : SSetPair.{w}) (n : ℕ) :
    F.map (P.homologyπ R n) ≫ (P.homologyObjCompIso F R n).hom =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app
          (P.right.chainComplex R) ≫
        HomologicalComplex.homologyMap
          ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.right) n ≫
          P.homologyπ (F.obj R) n := by
  rw [homologyObjCompIso_hom]
  exact F.map_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_inv _ _
    ((SSet.chainComplexFunctorObjCompMapIso F R).app P.right) (P.chainComplexObjCompMapIso F R)
    (map_chainComplexπ_comp_chainComplexObjCompMapIso_hom F R P) n

/-- For a faithful `F`, relative homology with coefficients in `F.obj R` vanishes exactly when
relative homology with coefficients in `R` does. -/
lemma isZero_homology_obj_iff [F.Faithful] (P : SSetPair.{w}) (n : ℕ) :
    IsZero (P.homology (F.obj R) n) ↔ IsZero (P.homology R n) :=
  (P.homologyObjCompIso F R n).isZero_iff.symm.trans (F.isZero_obj_iff _)

end SSetPair
