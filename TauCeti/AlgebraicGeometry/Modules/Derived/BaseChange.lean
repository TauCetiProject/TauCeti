/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Exact
public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# Open base change for total direct images

For a morphism `f : X ⟶ Y` and an open `U` of `Y`, restricting `Rf_*` to `U` agrees with
the total direct image along `f ∣_ U` of the restriction to `f ⁻¹ᵁ U`.
The natural isomorphism `AlgebraicGeometry.Scheme.Hom.restrictTotalDirectImageIso`
holds for unbounded complexes, with no assumptions on `f`.

Restriction is exact and preserves K-injective complexes. These two properties allow the
underived open base change isomorphism `TauCeti.AlgebraicGeometry.restrictPushforwardIso`
to pass to unbounded right derived functors. This is the locality input for studying
quasi-coherence of total direct images on affine opens of the target.

## References

* [Stacks Project, Lemma 20.32.4](https://stacks.math.columbia.edu/tag/08FE), open base change.
* [Stacks Project, Lemma 36.4.1](https://stacks.math.columbia.edu/tag/08D5), whose proof begins
  by working locally on the target.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Functor

universe w₁ w₂ w₃ w₄ u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
  [HasDerivedCategory.{w₂} Y.Modules] (f : X ⟶ Y) (U : Y.Opens)
  [HasDerivedCategory.{w₃} U.toScheme.Modules]
  [HasDerivedCategory.{w₄} (f ⁻¹ᵁ U).toScheme.Modules]

/-- **Open base change for the total direct image.** Restriction of `Rf_*` to an open `U` of
the target is the total direct image of restriction to its inverse image. -/
def restrictTotalDirectImageIso :
    f.totalDirectImage ⋙ U.ι.derivedRestrict ≅
      (f ⁻¹ᵁ U).ι.derivedRestrict ⋙ (f ∣_ U).totalDirectImage :=
  ((pushforward f).rightDerivedFunctorCompMapDerivedCategoryIso
    (Modules.restrictFunctor U.ι)).symm ≪≫
    NatIso.rightDerivedFunctor (TauCeti.AlgebraicGeometry.restrictPushforwardIso f U) ≪≫
    (Modules.restrictFunctor (f ⁻¹ᵁ U).ι).rightDerivedFunctorCompIso (pushforward (f ∣_ U))
      (fun I _ ↦ isKInjective_restrictFunctor_mapHomologicalComplex_obj _ I) ≪≫
    Functor.isoWhiskerRight
      (Modules.restrictFunctor (f ⁻¹ᵁ U).ι).rightDerivedFunctorIsoMapDerivedCategory
      (f ∣_ U).totalDirectImage

/-- The open base change isomorphism is induced by the ordinary open base change isomorphism:
its compatibility with the maps into total direct images, on the homotopy category. -/
@[reassoc]
lemma restrictTotalDirectImageIso_hom_app_fac (K : HomotopyCategory X.Modules (.up ℤ)) :
    U.ι.derivedRestrict.map ((pushforward f).rightDerivedFunctorUnith.app K) ≫
        (f.restrictTotalDirectImageIso U).hom.app (Qh.obj K) =
      (Modules.restrictFunctor U.ι).mapDerivedCategoryFactorsh.hom.app
          (((pushforward f).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((mapHomotopyCategoryCompIso
          (Iso.refl (pushforward f ⋙ Modules.restrictFunctor U.ι)) (.up ℤ)).hom.app K) ≫
        Qh.map ((NatIso.mapHomotopyCategory
          (TauCeti.AlgebraicGeometry.restrictPushforwardIso f U) (.up ℤ)).hom.app K) ≫
        Qh.map ((mapHomotopyCategoryCompIso
          (Iso.refl (Modules.restrictFunctor (f ⁻¹ᵁ U).ι ⋙ pushforward (f ∣_ U)))
          (.up ℤ)).inv.app K) ≫
        (pushforward (f ∣_ U)).rightDerivedFunctorUnith.app
          (((Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapHomotopyCategory (.up ℤ)).obj K) ≫
        (f ∣_ U).totalDirectImage.map
          ((Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapDerivedCategoryFactorsh.inv.app K) := by
  simp only [restrictTotalDirectImageIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, whiskerRight_app]
  rw [comp_rightDerivedFunctorCompMapDerivedCategoryIso_inv_app_assoc,
    NatIso.comp_rightDerivedFunctor_hom_app_assoc,
    comp_rightDerivedFunctorCompIso_hom_app_assoc, ← Functor.map_comp,
    comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app]

end AlgebraicGeometry.Scheme.Hom
