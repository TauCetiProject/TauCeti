/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ProjectionFormula
public import TauCeti.Algebra.Homology.Monoidal.Tensor.ProjectionFormula
import TauCeti.Algebra.Homology.Monoidal.KFlat.ProjectionFormula
import TauCeti.CategoryTheory.Monoidal.Closed.Equivalence

/-!
# K-flat complexes and restriction along open immersions

For an open subscheme `U` of a scheme `X` with inclusion `j`, a complex `K` of `𝒪_X`-modules and a
complex `E` of `𝒪_U`-modules, both unbounded, extension by zero satisfies the projection formula
`j_! (K|_U ⊗ E) ≅ K ⊗ j_! E` for total tensor products of complexes
(`AlgebraicGeometry.Scheme.Modules.extendByZeroProjectionComplexIso`). On each summand
`K^p ⊗ j_! E^q` it is the projection formula of module sheaves.

Restriction along any open immersion sends K-flat complexes of module sheaves to K-flat complexes
(`AlgebraicGeometry.Scheme.Modules.isKFlat_restrictFunctor_mapHomologicalComplex_obj`). Hence a
K-flat resolution on `X` restricts to a K-flat resolution on `U`, and the derived tensor product
can be computed on both schemes from the same resolution. No quasi-coherence or boundedness is
assumed.

## References

* Stacks Project, Lemma 18.27.9 (Tag 0E8I), the projection formula, and Lemma 21.17.4 (Tag 0E8K),
  restriction of K-flat complexes.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u

namespace AlgebraicGeometry.Scheme.Modules

section ProjectionFormula

variable {X : Scheme.{u}} (U : X.Opens)

/-- The projection formula `j_! (K|_U ⊗ E) ≅ K ⊗ j_! E` for extension by zero from an open
subscheme and the total tensor products of unbounded complexes of module sheaves. -/
def extendByZeroProjectionComplexIso (K : CochainComplex X.Modules ℤ)
    (E : CochainComplex U.toScheme.Modules ℤ) :
    ((extendByZero U).mapHomologicalComplex (.up ℤ)).obj
        (HomologicalComplex.tensorObj
          (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj K) E) ≅
      HomologicalComplex.tensorObj K (((extendByZero U).mapHomologicalComplex (.up ℤ)).obj E) :=
  (extendByZero U).projectionFormulaHomologicalComplexIso (restrictFunctor U.ι)
    (extendByZeroProjectionBifunctorIso U) K E

/-- On the summand of degrees `p` and `q`, the projection formula for complexes is the projection
formula for the module sheaves `K^p` and `E^q`. -/
@[reassoc (attr := simp)]
lemma map_ι_extendByZeroProjectionComplexIso_hom_f (K : CochainComplex X.Modules ℤ)
    (E : CochainComplex U.toScheme.Modules ℤ) (p q n : ℤ) (h : p + q = n) :
    (extendByZero U).map
          (ιTensorObj (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj K) E p q n h) ≫
        (extendByZeroProjectionComplexIso U K E).hom.f n =
      (extendByZeroProjectionIso U (K.X p)).hom.app (E.X q) ≫
        ιTensorObj K (((extendByZero U).mapHomologicalComplex (.up ℤ)).obj E) p q n h := by
  rw [extendByZeroProjectionComplexIso, Functor.map_ι_projectionFormulaHomologicalComplexIso_hom_f,
    Iso.app_hom, extendByZeroProjectionBifunctorIso_hom_app]

/-- On the summand of degrees `p` and `q`, the inverse projection formula for complexes is the
inverse projection formula for the module sheaves `K^p` and `E^q`. -/
@[reassoc (attr := simp)]
lemma ι_extendByZeroProjectionComplexIso_inv_f (K : CochainComplex X.Modules ℤ)
    (E : CochainComplex U.toScheme.Modules ℤ) (p q n : ℤ) (h : p + q = n) :
    ιTensorObj K (((extendByZero U).mapHomologicalComplex (.up ℤ)).obj E) p q n h ≫
        (extendByZeroProjectionComplexIso U K E).inv.f n =
      (extendByZeroProjectionIso U (K.X p)).inv.app (E.X q) ≫
        (extendByZero U).map
          (ιTensorObj (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj K) E p q n h) := by
  rw [extendByZeroProjectionComplexIso, Functor.ι_projectionFormulaHomologicalComplexIso_inv_f,
    Iso.app_inv, extendByZeroProjectionBifunctorIso_inv_app]

/-- For module sheaves `M` and `N` placed in degrees `p` and `q`, the projection formula for
complexes is, on the summand of these degrees, the projection formula for `M` and `N`. -/
@[reassoc]
lemma single_extendByZeroProjectionComplexIso_hom_f (M : X.Modules) (N : U.toScheme.Modules)
    (p q n : ℤ) (h : p + q = n) :
    (extendByZero U).map ((restrictFunctor U.ι).map (singleObjXSelf (.up ℤ) p M).inv ⊗ₘ
          (singleObjXSelf (.up ℤ) q N).inv) ≫
        (extendByZero U).map (ιTensorObj (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj
          ((single X.Modules (.up ℤ) p).obj M)) ((single U.toScheme.Modules (.up ℤ) q).obj N)
            p q n h) ≫
        (extendByZeroProjectionComplexIso U ((single X.Modules (.up ℤ) p).obj M)
          ((single U.toScheme.Modules (.up ℤ) q).obj N)).hom.f n =
      (extendByZeroProjectionIso U M).hom.app N ≫
        ((singleObjXSelf (.up ℤ) p M).inv ⊗ₘ
          (extendByZero U).map (singleObjXSelf (.up ℤ) q N).inv) ≫
        ιTensorObj ((single X.Modules (.up ℤ) p).obj M)
          (((extendByZero U).mapHomologicalComplex (.up ℤ)).obj
            ((single U.toScheme.Modules (.up ℤ) q).obj N)) p q n h := by
  have hnat := (extendByZeroProjectionBifunctorIso U).hom.naturality (X := (M, N))
    (Y := (((single X.Modules (.up ℤ) p).obj M).X p,
      ((single U.toScheme.Modules (.up ℤ) q).obj N).X q))
    ((singleObjXSelf (.up ℤ) p M).inv, (singleObjXSelf (.up ℤ) q N).inv)
  rw [map_ι_extendByZeroProjectionComplexIso_hom_f]
  simpa using hnat =≫ ιTensorObj ((single X.Modules (.up ℤ) p).obj M)
    (((extendByZero U).mapHomologicalComplex (.up ℤ)).obj
      ((single U.toScheme.Modules (.up ℤ) q).obj N)) p q n h

/-- The projection formula for complexes is natural in both complexes. -/
@[reassoc]
lemma extendByZeroProjectionComplexIso_hom_naturality {K K' : CochainComplex X.Modules ℤ}
    {E E' : CochainComplex U.toScheme.Modules ℤ} (f : K ⟶ K') (g : E ⟶ E') :
    ((extendByZero U).mapHomologicalComplex (.up ℤ)).map
          (HomologicalComplex.tensorHom
            (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map f) g) ≫
        (extendByZeroProjectionComplexIso U K' E').hom =
      (extendByZeroProjectionComplexIso U K E).hom ≫
        HomologicalComplex.tensorHom f (((extendByZero U).mapHomologicalComplex (.up ℤ)).map g) :=
  (extendByZero U).projectionFormulaHomologicalComplexIso_hom_naturality
    (restrictFunctor U.ι) (extendByZeroProjectionBifunctorIso U) K E f g

/-- The inverse projection formula for complexes is natural in both complexes. -/
@[reassoc]
lemma extendByZeroProjectionComplexIso_inv_naturality {K K' : CochainComplex X.Modules ℤ}
    {E E' : CochainComplex U.toScheme.Modules ℤ} (f : K ⟶ K') (g : E ⟶ E') :
    HomologicalComplex.tensorHom f (((extendByZero U).mapHomologicalComplex (.up ℤ)).map g) ≫
        (extendByZeroProjectionComplexIso U K' E').inv =
      (extendByZeroProjectionComplexIso U K E).inv ≫
        ((extendByZero U).mapHomologicalComplex (.up ℤ)).map
          (HomologicalComplex.tensorHom
            (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map f) g) :=
  (extendByZero U).projectionFormulaHomologicalComplexIso_inv_naturality
    (restrictFunctor U.ι) (extendByZeroProjectionBifunctorIso U) K E f g

end ProjectionFormula

/-- Restriction along an open immersion sends K-flat complexes of module sheaves to K-flat
complexes. -/
instance isKFlat_restrictFunctor_mapHomologicalComplex_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (K : CochainComplex Y.Modules ℤ) [K.IsKFlat] :
    CochainComplex.IsKFlat (((restrictFunctor f).mapHomologicalComplex (.up ℤ)).obj K) := by
  -- Factor `f` as an isomorphism `e` onto its open image followed by the inclusion of the image.
  let e := f.isoOpensRange
  have : (extendByZero f.opensRange).Faithful :=
    (extendByZeroAdjunction f.opensRange).faithful_L_of_mono_unit_app
  have := (extendByZeroAdjunction f.opensRange).isKFlat_mapHomologicalComplex_obj K
  have : (restrictFunctor e.hom).IsEquivalence :=
    restrictEquivalence_functor e ▸ (restrictEquivalence e).isEquivalence_functor
  have (M : f.opensRange.toScheme.Modules) : IsIso ((restrictFunctor e.hom).ihomComparison M) :=
    (restrictFunctor e.hom).ihomComparison_isIso_of_equivalence M
  let adj : (restrictFunctor e.hom).inv ⊣ restrictFunctor e.hom :=
    (restrictFunctor e.hom).asEquivalence.symm.toAdjunction
  have := adj.isKFlat_mapHomologicalComplex_obj
    (((restrictFunctor f.opensRange.ι).mapHomologicalComplex (.up ℤ)).obj K)
  exact CochainComplex.isKFlat_of_iso
    (K := ((restrictFunctor e.hom).mapHomologicalComplex _).obj
      (((restrictFunctor f.opensRange.ι).mapHomologicalComplex _).obj K))
    ((Functor.mapHomologicalComplexCompIso (restrictFunctorOpensRangeIso f) (.up ℤ)).app K)

end AlgebraicGeometry.Scheme.Modules
