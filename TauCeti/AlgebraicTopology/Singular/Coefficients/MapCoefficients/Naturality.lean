/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients

/-!
# Changing the category of coefficients is natural in the functor

Let `F : C ⥤ D` be an additive functor which preserves coproducts and homology. The identification
`F (Hₙ(X; R)) ≅ Hₙ(X; F R)` (`CategoryTheory.Functor.singularHomologyFunctorObjCompIso`) is natural
in the space `X`. This file shows that it is also natural in `F`: for a natural transformation
`τ : F ⟶ G` between two such functors, the square

```text
F (Hₙ(X; R)) ⟶ G (Hₙ(X; R))
     |               |
     ↓               ↓
Hₙ(X; F R)  ⟶  Hₙ(X; G R)
```

whose top map is `τ` at the homology of `X` and whose bottom map is the change of coefficients along
`τ_R : F R ⟶ G R`, commutes. For instance, for `F` and `G` the tensor products with two flat
modules, it expresses naturality in the flat module.

## Main results

* `CategoryTheory.NatTrans.mapHomologicalComplex_app_comp_singularChainComplexFunctorObjCompMapIso_hom_app`:
  `F (C(X; R)) ≅ C(X; F R)` is natural in `F`.
* `CategoryTheory.NatTrans.app_comp_singularHomologyFunctorObjCompIso_hom_app`:
  `F (Hₙ(X; R)) ≅ Hₙ(X; F R)` is natural in `F`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A (change of coefficients).
-/

public section

open AlgebraicTopology CategoryTheory Limits

universe w v v' u u'

namespace CategoryTheory.NatTrans

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  {F G : C ⥤ D} [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [G.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) G]
  (τ : F ⟶ G) (R : C)

/-- **The comparison `F (C(X; R)) ≅ C(X; F R)` is natural in the functor `F`**: applying a natural
transformation `τ : F ⟶ G` degreewise to the singular chains of `X` corresponds to the change of
coefficients along `τ.app R`. -/
@[reassoc]
lemma mapHomologicalComplex_app_comp_singularChainComplexFunctorObjCompMapIso_hom_app
    (X : TopCat.{w}) :
    (mapHomologicalComplex τ (.down ℕ)).app
          (((singularChainComplexFunctor C).obj R).obj X) ≫
        (Functor.singularChainComplexFunctorObjCompMapIso G R).hom.app X =
      (Functor.singularChainComplexFunctorObjCompMapIso F R).hom.app X ≫
        ((singularChainComplexFunctor D).map (τ.app R)).app X := by
  rw [Functor.singularChainComplexFunctorObjCompMapIso_hom_app,
    Functor.singularChainComplexFunctorObjCompMapIso_hom_app]
  -- Singular chains are by definition the simplicial chains of the singular simplicial set.
  exact SSet.mapHomologicalComplex_app_comp_chainComplexFunctorObjCompMapIso_hom_app
    (TopCat.toSSet.obj X) τ R

variable [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology]
  [G.PreservesHomology]

/-- **The comparison `F (Hₙ(X; R)) ≅ Hₙ(X; F R)` is natural in the functor `F`**: a natural
transformation `τ : F ⟶ G` at the homology of `X` corresponds to the change of coefficients along
`τ.app R`. -/
@[reassoc]
lemma app_comp_singularHomologyFunctorObjCompIso_hom_app (n : ℕ) (X : TopCat.{w}) :
    τ.app (((singularHomologyFunctor C n).obj R).obj X) ≫
        (Functor.singularHomologyFunctorObjCompIso G R n).hom.app X =
      (Functor.singularHomologyFunctorObjCompIso F R n).hom.app X ≫
        ((singularHomologyFunctor D n).map (τ.app R)).app X := by
  rw [Functor.singularHomologyFunctorObjCompIso_hom_app,
    Functor.singularHomologyFunctorObjCompIso_hom_app]
  refine (app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc
    (.down ℕ) n τ (((singularChainComplexFunctor C).obj R).obj X) _).trans ?_
  refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  -- `singularHomologyFunctor` is by definition singular chains followed by homology.
  exact ((CommSq.mk
      (mapHomologicalComplex_app_comp_singularChainComplexFunctorObjCompMapIso_hom_app τ R X)).map
    (HomologicalComplex.homologyFunctor D (.down ℕ) n)).w

end CategoryTheory.NatTrans
