/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Basic

/-!
# Changing the category of coefficients of singular homology

Let `F : C ⥤ D` be an additive functor between preadditive categories which preserves coproducts,
and let `R : C`. The singular `n`-chains of a space `X` with coefficients in `R` are a coproduct of
copies of `R`, one for each singular `n`-simplex, so applying `F` to them gives the singular
`n`-chains with coefficients in `F R`. This identifies the singular chain complex with coefficients
in `F R` with the image under `F` of the one with coefficients in `R`, naturally in `X`
(`CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso`); it is Mathlib's simplicial
statement `SSet.chainComplexFunctorObjCompMapIso` applied to the singular simplicial set. When `F`
also preserves homology, for instance when it is an exact functor of abelian categories, it follows
that `F` commutes with singular homology
(`CategoryTheory.Functor.singularHomologyFunctorObjCompIso`):

`F (Hₙ(X; R)) ≅ Hₙ(X; F R)`.

Naturality in the coefficient object is inherited from the simplicial statements
`SSet.chainComplexFunctorObjCompMapIso_inv_naturality_coeff` and
`SSet.homologyFunctorObjCompIso_inv_naturality_coeff`. Combining this comparison with a
coefficient isomorphism `M ≅ F.obj N` yields
`CategoryTheory.Functor.singularHomologyFunctorIsoOfIso`.

The main example is restriction of scalars `ModuleCat S ⥤ ModuleCat R` along a ring homomorphism
`R →+* S`: it preserves all colimits, being left adjoint to coextension of scalars, and it is exact.
So the homology with coefficients in an `S`-module `M`, regarded as an `R`-module, is the homology
with coefficients in `M` regarded as an `R`-module. Along `ℤ →+* ℤ/m` this compares integral chains
reduced modulo `m` with `ZMod m` chains; see
`TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence`.
Extension of scalars is another example of the chain-level statement, since it preserves colimits.

## Main declarations

* `CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso`: `F (C(X; R)) ≅ C(X; F R)`,
  naturally in `X`.
* `CategoryTheory.Functor.singularHomologyFunctorObjCompIso`: `F (Hₙ(X; R)) ≅ Hₙ(X; F R)`,
  naturally in `X`.
* `CategoryTheory.Functor.singularHomologyFunctorIsoOfIso`: `Hₙ(-; M) ≅ F (Hₙ(-; N))` from
  `M ≅ F.obj N`.
* `CategoryTheory.Functor.isZero_singularHomologyFunctor_iff`: when `F` is also faithful,
  `Hₙ(X; F R) = 0` if and only if `Hₙ(X; R) = 0`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

universe w v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C)

/-- **Singular chains commute with a coproduct-preserving functor of coefficients**: for an additive
functor `F : C ⥤ D` preserving coproducts, the singular chain complex with coefficients in `F R` is
the image under `F` of the one with coefficients in `R`, naturally in the space. -/
def singularChainComplexFunctorObjCompMapIso :
    (singularChainComplexFunctor C).obj R ⋙ F.mapHomologicalComplex (.down ℕ) ≅
      (singularChainComplexFunctor D).obj (F.obj R) :=
  Functor.isoWhiskerLeft TopCat.toSSet (SSet.chainComplexFunctorObjCompMapIso F R)

/-- The inverse of `F (C(X; R)) ≅ C(X; F R)` at a space `X` is the inverse of Mathlib's simplicial
comparison at the singular simplicial set of `X`. -/
lemma singularChainComplexFunctorObjCompMapIso_inv_app (X : TopCat.{w}) :
    (singularChainComplexFunctorObjCompMapIso F R).inv.app X =
      (SSet.chainComplexFunctorObjCompMapIso F R).inv.app (TopCat.toSSet.obj X) :=
  (rfl)

omit R in
/-- The inverse comparison `C(X; F R) ≅ F (C(X; R))` is natural in the coefficient object `R`. -/
@[reassoc]
lemma singularChainComplexFunctorObjCompMapIso_inv_naturality_coeff
    {R₁ R₂ : C} (φ : R₁ ⟶ R₂) (X : TopCat.{w}) :
    ((singularChainComplexFunctor D).map (F.map φ)).app X ≫
        (singularChainComplexFunctorObjCompMapIso F R₂).inv.app X =
      (singularChainComplexFunctorObjCompMapIso F R₁).inv.app X ≫
        (F.mapHomologicalComplex (.down ℕ)).map
          (((singularChainComplexFunctor C).map φ).app X) := by
  rw [singularChainComplexFunctorObjCompMapIso_inv_app,
    singularChainComplexFunctorObjCompMapIso_inv_app,
    TauCeti.singularChainComplexFunctor_map_app,
    TauCeti.singularChainComplexFunctor_map_app]
  exact SSet.chainComplexFunctorObjCompMapIso_inv_naturality_coeff F φ (TopCat.toSSet.obj X)

variable [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology]

/-- **Singular homology commutes with an exact coproduct-preserving functor of coefficients**: for
an additive functor `F : C ⥤ D` preserving coproducts and homology, `F (Hₙ(X; R)) ≅ Hₙ(X; F R)`,
naturally in the space. Its component at `X` is the comparison of the homology of the image complex
with the image of the homology, followed by the map induced by `F (C(X; R)) ≅ C(X; F R)`. -/
def singularHomologyFunctorObjCompIso (n : ℕ) :
    (singularHomologyFunctor C n).obj R ⋙ F ≅ (singularHomologyFunctor D n).obj (F.obj R) :=
  Functor.isoWhiskerLeft TopCat.toSSet (SSet.homologyFunctorObjCompIso F R n)

/-- The component at a space `X` of `F (Hₙ(X; R)) ≅ Hₙ(X; F R)` is the comparison of the image of
the homology with the homology of the image complex, followed by the map induced by
`F (C(X; R)) ≅ C(X; F R)`. -/
lemma singularHomologyFunctorObjCompIso_hom_app (n : ℕ) (X : TopCat.{w}) :
    (singularHomologyFunctorObjCompIso F R n).hom.app X =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app
          (((singularChainComplexFunctor C).obj R).obj X) ≫
        HomologicalComplex.homologyMap ((singularChainComplexFunctorObjCompMapIso F R).hom.app X)
          n :=
  SSet.homologyFunctorObjCompIso_hom_app F R n (TopCat.toSSet.obj X)

/-- The inverse of `F (Hₙ(X; R)) ≅ Hₙ(X; F R)` at a space `X` is the map induced by
`C(X; F R) ≅ F (C(X; R))`, followed by the comparison of the homology of the image complex with
the image of the homology. -/
lemma singularHomologyFunctorObjCompIso_inv_app (n : ℕ) (X : TopCat.{w}) :
    (singularHomologyFunctorObjCompIso F R n).inv.app X =
      HomologicalComplex.homologyMap ((singularChainComplexFunctorObjCompMapIso F R).inv.app X)
          n ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app
          (((singularChainComplexFunctor C).obj R).obj X) :=
  SSet.homologyFunctorObjCompIso_inv_app F R n (TopCat.toSSet.obj X)

omit R in
/-- The inverse comparison `Hₙ(X; F R) ≅ F (Hₙ(X; R))` is natural in the coefficient object `R`. -/
@[reassoc]
lemma singularHomologyFunctorObjCompIso_inv_naturality_coeff
    {R₁ R₂ : C} (φ : R₁ ⟶ R₂) (X : TopCat.{w}) (n : ℕ) :
    ((singularHomologyFunctor D n).map (F.map φ)).app X ≫
        (singularHomologyFunctorObjCompIso F R₂ n).inv.app X =
      (singularHomologyFunctorObjCompIso F R₁ n).inv.app X ≫
        F.map (((singularHomologyFunctor C n).map φ).app X) := by
  -- Both `singularHomologyFunctor` and `singularHomologyFunctorObjCompIso` are whiskered from
  -- `SSet`, whereas `singularHomologyFunctorObjCompIso_inv_app` expands past
  -- `SSet.homologyFunctorObjCompIso`.
  have hL : ((singularHomologyFunctor D n).map (F.map φ)).app X =
      HomologicalComplex.homologyMap
        (((singularChainComplexFunctor D).map (F.map φ)).app X) n := rfl
  have hR : ((singularHomologyFunctor C n).map φ).app X =
      HomologicalComplex.homologyMap
        (((singularChainComplexFunctor C).map φ).app X) n := rfl
  have hI (R : C) : (singularHomologyFunctorObjCompIso F R n).inv.app X =
      (SSet.homologyFunctorObjCompIso F R n).inv.app (TopCat.toSSet.obj X) := rfl
  rw [hL, hR, hI, hI, TauCeti.singularChainComplexFunctor_map_app,
    TauCeti.singularChainComplexFunctor_map_app]
  exact SSet.homologyFunctorObjCompIso_inv_naturality_coeff F φ (TopCat.toSSet.obj X) n

omit R in
/-- Given an isomorphism `φ : M ≅ F.obj N`, singular homology with coefficients in `M` is
naturally isomorphic to singular homology with coefficients in `N` postcomposed with `F`. -/
def singularHomologyFunctorIsoOfIso {M : D} {N : C} (φ : M ≅ F.obj N) (n : ℕ) :
    (singularHomologyFunctor D n).obj M ≅ (singularHomologyFunctor C n).obj N ⋙ F :=
  (singularHomologyFunctor D n).mapIso φ ≪≫ (singularHomologyFunctorObjCompIso F N n).symm

omit R in
/-- The forward component at `X` of `CategoryTheory.Functor.singularHomologyFunctorIsoOfIso`. -/
lemma singularHomologyFunctorIsoOfIso_hom_app {M : D} {N : C} (φ : M ≅ F.obj N) (n : ℕ)
    (X : TopCat.{w}) :
    (singularHomologyFunctorIsoOfIso F φ n).hom.app X =
      ((singularHomologyFunctor D n).map φ.hom).app X ≫
        (singularHomologyFunctorObjCompIso F N n).inv.app X :=
  (rfl)

omit R in
/-- The inverse component at `X` of `CategoryTheory.Functor.singularHomologyFunctorIsoOfIso`. -/
lemma singularHomologyFunctorIsoOfIso_inv_app {M : D} {N : C} (φ : M ≅ F.obj N) (n : ℕ)
    (X : TopCat.{w}) :
    (singularHomologyFunctorIsoOfIso F φ n).inv.app X =
      (singularHomologyFunctorObjCompIso F N n).hom.app X ≫
        ((singularHomologyFunctor D n).map φ.inv).app X :=
  (rfl)

/-- For a faithful additive functor `F : C ⥤ D` preserving coproducts and homology,
`Hₙ(X; F R) = 0` if and only if `Hₙ(X; R) = 0`. -/
lemma isZero_singularHomologyFunctor_iff [F.Faithful] (n : ℕ) (X : TopCat.{w}) :
    IsZero (((singularHomologyFunctor D n).obj (F.obj R)).obj X) ↔
      IsZero (((singularHomologyFunctor C n).obj R).obj X) := by
  rw [← ((singularHomologyFunctorObjCompIso F R n).app X).isZero_iff,
    IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, Functor.comp_obj, ← F.map_id, F.map_eq_zero_iff]

end CategoryTheory.Functor
