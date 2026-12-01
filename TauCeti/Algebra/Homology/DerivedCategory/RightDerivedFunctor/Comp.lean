/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.HomotopyCategory.KInjective

/-!
# The right derived functor of a composite

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories with K-injective
replacements. If `F` sends K-injective complexes to K-injective complexes, then the unbounded right
derived functor of the composite is the composite of the right derived functors:
`R(F ⋙ G) ≅ RF ⋙ RG` (`CategoryTheory.Functor.rightDerivedFunctorCompIso`). Indeed `RF` sends
`X` to `F(I)` for a K-injective replacement `I` of `X`, and `F(I)` is its own K-injective
replacement. This applies when `F` is right adjoint to a functor preserving finite limits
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

/-- The comparison `F(I(X)) ⟶ I(RF(X))` between `F` applied to the K-injective replacement of
`X` and the K-injective replacement of its image in the derived category, the unit of
`Qh ⊣ kInjectiveReplacement D`. It is an isomorphism when `F` preserves K-injective complexes. -/
abbrev rightDerivedFunctorKInjectiveUnit :
    kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⟶
      (kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh) ⋙
        kInjectiveReplacement D :=
  whiskerLeft (kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ))
    (kInjectiveReplacementAdjunction D).unit

/-- If `F` preserves K-injective complexes, then `F(I(X))` is K-injective, so the comparison
`F(I(X)) ⟶ I(RF(X))` is an isomorphism. -/
lemma isIso_rightDerivedFunctorKInjectiveUnit
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) :
    IsIso (F.rightDerivedFunctorKInjectiveUnit) := by
  have (X : DerivedCategory C) : IsIso ((F.rightDerivedFunctorKInjectiveUnit).app X) := by
    have : CochainComplex.IsKInjective
        ((F.mapHomotopyCategory (.up ℤ)).obj ((kInjectiveReplacement C).obj X)).as :=
      hF _ inferInstance
    exact inferInstanceAs (IsIso ((kInjectiveReplacementAdjunction D).unit.app
      ((F.mapHomotopyCategory (.up ℤ)).obj ((kInjectiveReplacement C).obj X))))
  exact NatIso.isIso_of_isIso_app _

/-- **The right derived functor of a composite.** If `F` sends K-injective complexes to
K-injective complexes, then `R(F ⋙ G) ≅ RF ⋙ RG`. -/
def rightDerivedFunctorCompIso
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) :
    (F ⋙ G).rightDerivedFunctor ≅ F.rightDerivedFunctor ⋙ G.rightDerivedFunctor :=
  have := F.isIso_rightDerivedFunctorKInjectiveUnit hF
  (F ⋙ G).rightDerivedFunctorIsoKInjectiveReplacement ≪≫
    isoWhiskerLeft (kInjectiveReplacement C)
      (isoWhiskerRight (F.mapHomotopyCategoryCompIso (G := G) (Iso.refl _) (.up ℤ)).symm Qh) ≪≫
    isoWhiskerRight (asIso F.rightDerivedFunctorKInjectiveUnit)
      (G.mapHomotopyCategory (.up ℤ) ⋙ Qh) ≪≫
    isoWhiskerLeft (kInjectiveReplacement C ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh)
      G.rightDerivedFunctorIsoKInjectiveReplacement.symm ≪≫
    isoWhiskerRight F.rightDerivedFunctorIsoKInjectiveReplacement.symm G.rightDerivedFunctor

/-- **The right derived functor of a composite with a right adjoint.** If `F` is right adjoint
to a functor preserving finite limits, then `R(F ⋙ G) ≅ RF ⋙ RG`. -/
def rightDerivedFunctorCompIsoOfAdjunction {L : D ⥤ C} (adj : L ⊣ F)
    [PreservesFiniteLimits L] :
    (F ⋙ G).rightDerivedFunctor ≅ F.rightDerivedFunctor ⋙ G.rightDerivedFunctor :=
  F.rightDerivedFunctorCompIso G fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I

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

end CategoryTheory.Functor
