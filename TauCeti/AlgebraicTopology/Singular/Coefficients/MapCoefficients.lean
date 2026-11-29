/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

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
    singularChainComplexFunctorObjCompMapIso_inv_app]
  change ((SSet.chainComplexFunctor D).map (F.map φ)).app (TopCat.toSSet.obj X) ≫
      ((SSet.chainComplexFunctorObjCompMapIso F R₂).app (TopCat.toSSet.obj X)).inv =
    ((SSet.chainComplexFunctorObjCompMapIso F R₁).app (TopCat.toSSet.obj X)).inv ≫
      (F.mapHomologicalComplex (.down ℕ)).map
        (((SSet.chainComplexFunctor C).map φ).app (TopCat.toSSet.obj X))
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  ext n
  refine (isColimitOfPreserves F ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R₁ n)).hom_ext
    fun ⟨x⟩ ↦ ?_
  dsimp [SSet.chainComplexXCofan]
  have hL : (TopCat.toSSet.obj X).ιChainComplex x ≫
      (((SSet.chainComplexFunctor C).map φ).app (TopCat.toSSet.obj X)).f n =
      φ ≫ (TopCat.toSSet.obj X).ιChainComplex x := by
    dsimp [SSet.chainComplexFunctor, SSet.ιChainComplex]
    simp
  have hR : (TopCat.toSSet.obj X).ιChainComplex x ≫
      (((SSet.chainComplexFunctor D).map (F.map φ)).app (TopCat.toSSet.obj X)).f n =
      F.map φ ≫ (TopCat.toSSet.obj X).ιChainComplex x := by
    dsimp [SSet.chainComplexFunctor, SSet.ιChainComplex]
    simp
  rw [← Category.assoc, SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f, hR,
    ← Category.assoc, ← F.map_comp, hL, F.map_comp_assoc,
    SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f]

variable [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology]

/-- **Singular homology commutes with an exact coproduct-preserving functor of coefficients**: for
an additive functor `F : C ⥤ D` preserving coproducts and homology, `F (Hₙ(X; R)) ≅ Hₙ(X; F R)`,
naturally in the space. Its component at `X` is the comparison of the homology of the image complex
with the image of the homology, followed by the map induced by `F (C(X; R)) ≅ C(X; F R)`. -/
def singularHomologyFunctorObjCompIso (n : ℕ) :
    (singularHomologyFunctor C n).obj R ⋙ F ≅ (singularHomologyFunctor D n).obj (F.obj R) :=
  -- Mathlib's `singularHomologyFunctor` is by definition singular chains followed by homology
  Functor.isoWhiskerLeft ((singularChainComplexFunctor C).obj R)
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).symm ≪≫
    Functor.isoWhiskerRight (singularChainComplexFunctorObjCompMapIso F R)
      (HomologicalComplex.homologyFunctor D (.down ℕ) n)

/-- The component at a space `X` of `F (Hₙ(X; R)) ≅ Hₙ(X; F R)` is the comparison of the image of
the homology with the homology of the image complex, followed by the map induced by
`F (C(X; R)) ≅ C(X; F R)`. -/
lemma singularHomologyFunctorObjCompIso_hom_app (n : ℕ) (X : TopCat.{w}) :
    (singularHomologyFunctorObjCompIso F R n).hom.app X =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app
          (((singularChainComplexFunctor C).obj R).obj X) ≫
        HomologicalComplex.homologyMap ((singularChainComplexFunctorObjCompMapIso F R).hom.app X)
          n :=
  (rfl)

/-- The inverse of `F (Hₙ(X; R)) ≅ Hₙ(X; F R)` at a space `X` is the map induced by
`C(X; F R) ≅ F (C(X; R))`, followed by the comparison of the homology of the image complex with
the image of the homology. -/
lemma singularHomologyFunctorObjCompIso_inv_app (n : ℕ) (X : TopCat.{w}) :
    (singularHomologyFunctorObjCompIso F R n).inv.app X =
      HomologicalComplex.homologyMap ((singularChainComplexFunctorObjCompMapIso F R).inv.app X)
          n ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app
          (((singularChainComplexFunctor C).obj R).obj X) :=
  (rfl)

omit R in
/-- The inverse comparison `Hₙ(X; F R) ≅ F (Hₙ(X; R))` is natural in the coefficient object `R`. -/
@[reassoc]
lemma singularHomologyFunctorObjCompIso_inv_naturality_coeff
    {R₁ R₂ : C} (φ : R₁ ⟶ R₂) (X : TopCat.{w}) (n : ℕ) :
    ((singularHomologyFunctor D n).map (F.map φ)).app X ≫
        (singularHomologyFunctorObjCompIso F R₂ n).inv.app X =
      (singularHomologyFunctorObjCompIso F R₁ n).inv.app X ≫
        F.map (((singularHomologyFunctor C n).map φ).app X) := by
  rw [singularHomologyFunctorObjCompIso_inv_app,
    singularHomologyFunctorObjCompIso_inv_app]
  have hchain : HomologicalComplex.homologyMap
        (((singularChainComplexFunctor D).map (F.map φ)).app X) n ≫
      HomologicalComplex.homologyMap
        ((singularChainComplexFunctorObjCompMapIso F R₂).inv.app X) n =
      HomologicalComplex.homologyMap
        ((singularChainComplexFunctorObjCompMapIso F R₁).inv.app X) n ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map
          (((singularChainComplexFunctor C).map φ).app X)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · n)
      (singularChainComplexFunctorObjCompMapIso_inv_naturality_coeff F φ X)
  have hnat := (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.naturality
    (((singularChainComplexFunctor C).map φ).app X)
  dsimp [HomologicalComplex.homologyFunctor] at hnat
  change HomologicalComplex.homologyMap
        (((singularChainComplexFunctor D).map (F.map φ)).app X) n ≫
      HomologicalComplex.homologyMap
        ((singularChainComplexFunctorObjCompMapIso F R₂).inv.app X) n ≫
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app _ =
    (HomologicalComplex.homologyMap
        ((singularChainComplexFunctorObjCompMapIso F R₁).inv.app X) n ≫
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app _) ≫
      F.map (HomologicalComplex.homologyMap
        (((singularChainComplexFunctor C).map φ).app X) n)
  rw [← Category.assoc, hchain, Category.assoc, hnat, Category.assoc]

/-- For a faithful additive functor `F : C ⥤ D` preserving coproducts and homology,
`Hₙ(X; F R) = 0` if and only if `Hₙ(X; R) = 0`. -/
lemma isZero_singularHomologyFunctor_iff [F.Faithful] (n : ℕ) (X : TopCat.{w}) :
    IsZero (((singularHomologyFunctor D n).obj (F.obj R)).obj X) ↔
      IsZero (((singularHomologyFunctor C n).obj R).obj X) := by
  rw [← ((singularHomologyFunctorObjCompIso F R n).app X).isZero_iff,
    IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, Functor.comp_obj, ← F.map_id, F.map_eq_zero_iff]

end CategoryTheory.Functor
