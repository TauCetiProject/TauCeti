/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.CompSpectralSequence

/-!
# The abutment of the spectral sequence of a composite of right derived functors

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories with
K-injective replacements. The spectral sequence of the composite,
`E₂^{p,q} = RᵖG(RᵠF(X)) ⇒ H^{p+q}(RG(RF(X[0])))`
(`CategoryTheory.Functor.rightDerivedCompSpectralSequence`), abuts to the right derived functors
of the composite when `F` sends K-injective complexes to K-injective complexes:
the abutment in degree `n` is `Rⁿ(F ⋙ G)(X)`, naturally in `X`
(`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIso`). This combines the
identification of the abutment of a truncation spectral object with `Hⁿ(RG(RF(X[0])))` and the
composite isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` (`CategoryTheory.Functor.rightDerivedCompHomologyIso`).

The hypothesis holds when `F` is right adjoint to a functor preserving finite limits
(`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction`). For the direct
images `f_*`, `g_*` of sheaves along morphisms of sites, whose inverse images are exact, this is
the relative Leray spectral sequence `Rᵖg_* Rᵠf_* F ⇒ R^{p+q}(g ∘ f)_* F`.

## Main definitions and results

* `CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIso`: the abutment in degree `n`
  is `Rⁿ(F ⋙ G)(X)`, with its naturality
  `rightDerivedCompSpectralObjectAbutmentIso_hom_naturality`.
* `CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction`: the same for a
  right adjoint `F` whose left adjoint preserves finite limits.

## References

* [Stacks Project, Lemma 21.14.7 (Tag 0734)](https://stacks.math.columbia.edu/tag/0734), the
  relative Leray spectral sequence.
-/

public section

open CategoryTheory DerivedCategory Triangulated Abelian.SpectralObject Limits

universe w w' w'' v v' v'' u u' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w'} D] [TauCeti.HasKInjectiveResolutions D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- The `n`th shift of `H⁰ ∘ RG` for the composite shift sequence is `Hⁿ ∘ RG`. -/
noncomputable def rightDerivedFunctorCompHomologyFunctorShiftIso (n : ℤ) :
    (G.rightDerivedFunctor ⋙ homologyFunctor E 0).shift n ≅
      G.rightDerivedFunctor ⋙ homologyFunctor E n :=
  Iso.refl _

/-- If `F` sends K-injective complexes to K-injective complexes, the abutment in degree `n` of
the spectral sequence `RᵖG(RᵠF(X)) ⇒ H^{p+q}(RG(RF(X[0])))` of a composite is `Rⁿ(F ⋙ G)(X)`. -/
noncomputable def rightDerivedCompSpectralObjectAbutmentIso
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) (X : C) (n : ℕ) :
    (rightDerivedCompSpectralObject F G X).abutment n ≅ ((F ⋙ G).rightDerived n).obj X :=
  TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
      (G.rightDerivedFunctor ⋙ homologyFunctor E 0)
      (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) n ≪≫
    (G.rightDerivedFunctorCompHomologyFunctorShiftIso n).app _ ≪≫
    (F.rightDerivedCompHomologyIso G hF n).symm.app X

/-- The identification of the abutment with `Rⁿ(F ⋙ G)(X)` is the identification of the
abutment of the truncation spectral object with `(H⁰ ∘ RG).shift n (RF(X[0]))`, which is
`Hⁿ(RG(RF(X[0])))`, followed by the inverse of `rightDerivedCompHomologyIso`. -/
lemma rightDerivedCompSpectralObjectAbutmentIso_hom
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) (X : C) (n : ℕ) :
    (F.rightDerivedCompSpectralObjectAbutmentIso G hF X n).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
          (G.rightDerivedFunctor ⋙ homologyFunctor E 0)
          (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) n).hom ≫
        (G.rightDerivedFunctorCompHomologyFunctorShiftIso n).hom.app _ ≫
        (F.rightDerivedCompHomologyIso G hF n).inv.app X := by
  rfl

/-- The identification of the abutment with `Rⁿ(F ⋙ G)(X)` is natural in `X`. -/
@[reassoc]
lemma rightDerivedCompSpectralObjectAbutmentIso_hom_naturality
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I))
    {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (((rightDerivedCompSpectralObjectFunctor F G).map f).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (F.rightDerivedCompSpectralObjectAbutmentIso G hF Y n).hom =
    (F.rightDerivedCompSpectralObjectAbutmentIso G hF X n).hom ≫
      ((F ⋙ G).rightDerived n).map f := by
  have h₁ := TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso_hom_naturality
    (G.rightDerivedFunctor ⋙ homologyFunctor E 0)
    (F.rightDerivedFunctor.map ((singleFunctor C 0).map f)) (n : ℤ)
  have h₂ := (G.rightDerivedFunctorCompHomologyFunctorShiftIso n).hom.naturality
    (F.rightDerivedFunctor.map ((singleFunctor C 0).map f))
  have h₃ := (F.rightDerivedCompHomologyIso G hF n).inv.naturality f
  simp only [Functor.comp_map] at h₂ h₃
  simp only [rightDerivedCompSpectralObjectAbutmentIso_hom, rightDerivedCompSpectralObjectFunctor,
    rightDerivedSpectralObjectFunctor, Functor.comp_map, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

/-- If `F` is right adjoint to a functor preserving finite limits, the abutment in degree `n` of
the spectral sequence `RᵖG(RᵠF(X)) ⇒ H^{p+q}(RG(RF(X[0])))` of a composite is `Rⁿ(F ⋙ G)(X)`.
For direct images of sheaves this is the abutment `R^{p+q}(g ∘ f)_* F` of the relative Leray
spectral sequence. -/
noncomputable abbrev rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction {L : D ⥤ C}
    (adj : L ⊣ F) [PreservesFiniteLimits L] (X : C) (n : ℕ) :
    (rightDerivedCompSpectralObject F G X).abutment n ≅ ((F ⋙ G).rightDerived n).obj X :=
  F.rightDerivedCompSpectralObjectAbutmentIso G
    (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I) X n

end CategoryTheory.Functor
