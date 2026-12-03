/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.HomotopyCategory.Functor
public import TauCeti.Algebra.Homology.HomotopyCategory.KInjective

/-!
# The right derived functor of a composite

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories with K-injective
replacements. If `F` sends K-injective complexes to K-injective complexes, then the unbounded right
derived functor of the composite is the composite of the right derived functors:
`R(F ⋙ G) ≅ RF ⋙ RG` (`CategoryTheory.Functor.rightDerivedFunctorCompIso`). This isomorphism is
Mathlib's comparison morphism `CategoryTheory.Functor.natTransOfIsRightDerivedFunctorComp`, so it
is compatible with the comparisons `F(K) ⟶ RF(K)`
(`CategoryTheory.Functor.comp_rightDerivedFunctorCompIso_hom_app`). It is invertible because `RF`
sends `X` to `F(I)` for a K-injective replacement `I` of `X`, and `F(I)` is K-injective, so that
`RG(F(I)) ≅ G(F(I))`. This applies when `F` is right adjoint to a functor preserving finite limits
(`CategoryTheory.Functor.rightDerivedFunctorCompIsoOfAdjunction`), for instance the direct image
of sheaves along a morphism of sites, whose inverse image is exact.

On an object placed in degree `0`, the classical right derived functors of the composite are
therefore the cohomology of `RG(RF(X[0]))`:
`Rⁿ(F ⋙ G)(X) ≅ Hⁿ(RG(RF(X[0])))` (`CategoryTheory.Functor.rightDerivedCompHomologyIso`), the
abutment of the spectral sequence `RᵖG(RᵠF(X)) ⇒ R^{p+q}(F ⋙ G)(X)`.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Lemma 21.14.7 (Tag 0734)](https://stacks.math.columbia.edu/tag/0734), the
  relative Leray spectral sequence.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Limits TauCeti

universe w w' w'' v v' v'' u u' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  [HasKInjectiveResolutions D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- If `F` sends K-injective complexes to K-injective complexes, then Mathlib's comparison
morphism `R(F ⋙ G) ⟶ RF ⋙ RG` is an isomorphism: every object is the image of its K-injective
replacement `I`, and on `I` all three comparisons `F(I) ⟶ RF(I)`, `G(F(I)) ⟶ RG(F(I))` and
`(F ⋙ G)(I) ⟶ R(F ⋙ G)(I)` are isomorphisms. -/
private lemma isIso_natTransOfIsRightDerivedFunctorComp_rightDerivedFunctorUnith
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) :
    IsIso (natTransOfIsRightDerivedFunctorComp (F.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ))
      Qh Qh Qh (HomotopyCategory.quasiIso C (.up ℤ)) F.rightDerivedFunctorUnith
      G.rightDerivedFunctorUnith (F ⋙ G).rightDerivedFunctorUnith) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  let I := ((kInjectiveReplacement C).obj Y).as
  -- The counit identifies `Y` with the image of the class of `I`; the class of `I` is the
  -- K-injective replacement itself by structure eta in the homotopy category.
  rw [← NatTrans.isIso_app_iff_of_iso _ (asIso ((kInjectiveReplacementAdjunction C).counit.app Y) :
    Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj I) ≅ Y)]
  have : CochainComplex.IsKInjective ((HomotopyCategory.quotient C (.up ℤ)).obj I).as := by
    rw [HomotopyCategory.quotient_obj_as]
    infer_instance
  have : CochainComplex.IsKInjective
      ((F.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient C (.up ℤ)).obj I)).as := by
    rw [mapHomotopyCategory_obj_quotient_obj, HomotopyCategory.quotient_obj_as]
    exact hF I inferInstance
  exact isIso_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ _

/-- **The right derived functor of a composite.** If `F` sends K-injective complexes to
K-injective complexes, then `R(F ⋙ G) ≅ RF ⋙ RG`, through Mathlib's comparison morphism
`CategoryTheory.Functor.natTransOfIsRightDerivedFunctorComp` for composites of right derived
functors. -/
def rightDerivedFunctorCompIso
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) :
    (F ⋙ G).rightDerivedFunctor ≅ F.rightDerivedFunctor ⋙ G.rightDerivedFunctor :=
  have := F.isIso_natTransOfIsRightDerivedFunctorComp_rightDerivedFunctorUnith G hF
  asIso (natTransOfIsRightDerivedFunctorComp (F.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ))
    Qh Qh Qh (HomotopyCategory.quasiIso C (.up ℤ)) F.rightDerivedFunctorUnith
    G.rightDerivedFunctorUnith (F ⋙ G).rightDerivedFunctorUnith)

/-- The isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` is Mathlib's comparison morphism for the composite of
right derived functors. -/
lemma rightDerivedFunctorCompIso_hom
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) :
    (F.rightDerivedFunctorCompIso G hF).hom =
      natTransOfIsRightDerivedFunctorComp (F.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ))
        Qh Qh Qh (HomotopyCategory.quasiIso C (.up ℤ)) F.rightDerivedFunctorUnith
        G.rightDerivedFunctorUnith (F ⋙ G).rightDerivedFunctorUnith := by
  simp only [rightDerivedFunctorCompIso, asIso_hom]

/-- The isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` is compatible with the comparisons `F(K) ⟶ RF(K)`: on
the class of a complex `K`, the comparison for `F ⋙ G` followed by it is the comparison for `G`
at `F(K)` followed by `RG` applied to the comparison for `F`. -/
@[reassoc]
lemma comp_rightDerivedFunctorCompIso_hom_app
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I))
    (K : HomotopyCategory C (.up ℤ)) :
    (F ⋙ G).rightDerivedFunctorUnith.app K ≫
        (F.rightDerivedFunctorCompIso G hF).hom.app (Qh.obj K) =
      Qh.map ((F.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app K) ≫
        G.rightDerivedFunctorUnith.app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫
          G.rightDerivedFunctor.map (F.rightDerivedFunctorUnith.app K) :=
  comp_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ K

/-- **The right derived functor of a composite with a right adjoint.** If `F` is right adjoint
to a functor preserving finite limits, then `R(F ⋙ G) ≅ RF ⋙ RG`. -/
def rightDerivedFunctorCompIsoOfAdjunction {L : D ⥤ C} (adj : L ⊣ F)
    [PreservesFiniteLimits L] :
    (F ⋙ G).rightDerivedFunctor ≅ F.rightDerivedFunctor ⋙ G.rightDerivedFunctor :=
  F.rightDerivedFunctorCompIso G fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I

/-- The isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` for a right adjoint `F` is the general composite
isomorphism, so `rightDerivedFunctorCompIso_hom` and `comp_rightDerivedFunctorCompIso_hom_app`
apply to it. -/
lemma rightDerivedFunctorCompIsoOfAdjunction_eq {L : D ⥤ C} (adj : L ⊣ F)
    [PreservesFiniteLimits L] :
    F.rightDerivedFunctorCompIsoOfAdjunction G adj =
      F.rightDerivedFunctorCompIso G
        fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I :=
  (rfl)

variable [HasInjectiveResolutions C]

/-- If `F` sends K-injective complexes to K-injective complexes, then the classical right derived
functors of `F ⋙ G` on an object `X` are the cohomology of `RG(RF(X[0]))`:
`Rⁿ(F ⋙ G)(X) ≅ Hⁿ(RG(RF(X[0])))`, naturally in `X`. -/
def rightDerivedCompHomologyIso
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) (n : ℕ) :
    (F ⋙ G).rightDerived n ≅
      singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ G.rightDerivedFunctor ⋙
        homologyFunctor E n :=
  ((F ⋙ G).rightDerivedFunctorHomologyIso n).symm ≪≫
    isoWhiskerLeft (singleFunctor C 0)
      (isoWhiskerRight (F.rightDerivedFunctorCompIso G hF) (homologyFunctor E n))

/-- On an object `X`, the isomorphism `Rⁿ(F ⋙ G)(X) ≅ Hⁿ(RG(RF(X[0])))` is the inverse of the
identification of `Rⁿ(F ⋙ G)(X)` with `Hⁿ(R(F ⋙ G)(X[0]))` followed by the cohomology of the
composite isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` at `X[0]`. -/
lemma rightDerivedCompHomologyIso_hom_app
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) (n : ℕ) (X : C) :
    (F.rightDerivedCompHomologyIso G hF n).hom.app X =
      ((F ⋙ G).rightDerivedFunctorHomologyIso n).inv.app X ≫
        (homologyFunctor E n).map
          ((F.rightDerivedFunctorCompIso G hF).hom.app ((singleFunctor C 0).obj X)) := by
  simp [rightDerivedCompHomologyIso]

end CategoryTheory.Functor
