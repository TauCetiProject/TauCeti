/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.SpectralSequence

/-!
# The abutment of the spectral sequence of a composite of right derived functors

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories with
K-injective replacements. The spectral sequence of the composite,
`E₂^{p,q} = RᵖG(RᵠF(X)) ⇒ H^{p+q}(RG(RF(X[0])))`
(`CategoryTheory.Functor.rightDerivedCompSpectralSequence`), abuts to the right derived functors
of the composite when `F` sends K-injective complexes to K-injective complexes:
the abutment in degree `n` is `Rⁿ(F ⋙ G)(X)`, naturally in `X`
(`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIso`). This is the abutment
identification `CategoryTheory.Functor.rightDerivedSpectralObjectAbutmentIso` of the truncation
spectral object for `H = H⁰ ∘ RG`, applied to the composite isomorphism
`Rⁿ(F ⋙ G)(X) ≅ Hⁿ(RG(RF(X[0])))` (`CategoryTheory.Functor.rightDerivedCompHomologyIso`).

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
* `CategoryTheory.Functor.rightDerivedFunctorCompSpectralObjectAbutmentIso`: for the spectral
  sequence `RᵖG(Hᵠ(RF(K))) ⇒ H^{p+q}(RG(RF(K)))` of a complex `K`, the abutment in degree `n` is
  `Hⁿ(R(F ⋙ G)(K))`, naturally in `K`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Sections 5.7 (hyperhomology) and 5.8 (Grothendieck spectral sequences), for the
  hypercohomology and Grothendieck spectral sequences of a bounded below complex.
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

/-- If `F` sends K-injective complexes to K-injective complexes, the abutment in degree `n` of
the spectral sequence `RᵖG(RᵠF(X)) ⇒ H^{p+q}(RG(RF(X[0])))` of a composite is `Rⁿ(F ⋙ G)(X)`.
The `n`th shift of `H⁰ ∘ RG` (for the composite shift sequence) is `RG ⋙ homologyFunctor E n`
by definition, so the inverse of `rightDerivedCompHomologyIso` identifies it with `Rⁿ(F ⋙ G)` on
`RF(X[0])`. -/
noncomputable def rightDerivedCompSpectralObjectAbutmentIso
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) (X : C) (n : ℕ) :
    (rightDerivedCompSpectralObject F G X).abutment n ≅ ((F ⋙ G).rightDerived n).obj X :=
  F.rightDerivedSpectralObjectAbutmentIso (H := G.rightDerivedFunctor ⋙ homologyFunctor E 0) X n
    (F.rightDerivedCompHomologyIso G hF n).symm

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
        (F.rightDerivedCompHomologyIso G hF n).inv.app X :=
  F.rightDerivedSpectralObjectAbutmentIso_hom X n _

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
      ((F ⋙ G).rightDerived n).map f :=
  F.rightDerivedSpectralObjectAbutmentIso_hom_naturality
    (H := G.rightDerivedFunctor ⋙ homologyFunctor E 0) f n
    (F.rightDerivedCompHomologyIso G hF n).symm

/-- If `F` is right adjoint to a functor preserving finite limits, the abutment in degree `n` of
the spectral sequence `RᵖG(RᵠF(X)) ⇒ H^{p+q}(RG(RF(X[0])))` of a composite is `Rⁿ(F ⋙ G)(X)`.
For direct images of sheaves this is the abutment `R^{p+q}(g ∘ f)_* F` of the relative Leray
spectral sequence. -/
noncomputable def rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction {L : D ⥤ C}
    (adj : L ⊣ F) [PreservesFiniteLimits L] (X : C) (n : ℕ) :
    (rightDerivedCompSpectralObject F G X).abutment n ≅ ((F ⋙ G).rightDerived n).obj X :=
  F.rightDerivedCompSpectralObjectAbutmentIso G
    (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I) X n

/-- The abutment identification for a right adjoint `F` is
`rightDerivedCompSpectralObjectAbutmentIso`, so its `_hom` and naturality lemmas apply to it. -/
lemma rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction_eq {L : D ⥤ C} (adj : L ⊣ F)
    [PreservesFiniteLimits L] (X : C) (n : ℕ) :
    F.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction G adj X n =
      F.rightDerivedCompSpectralObjectAbutmentIso G
        (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I) X n :=
  (rfl)

/-! ### Complexes -/

section Complex

omit [HasInjectiveResolutions C]

/-- If `F` sends K-injective complexes to K-injective complexes, the abutment in degree `n` of
the spectral sequence `RᵖG(Hᵠ(RF(K))) ⇒ H^{p+q}(RG(RF(K)))` of a composite on a complex `K` in
`D(C)` is `Hⁿ(R(F ⋙ G)(K))`: the abutment `Hⁿ(RG(RF(K)))` of the hypercohomology spectral
sequence of `G` on `RF(K)` (`CategoryTheory.Functor.rightHyperderivedSpectralObjectAbutmentIso`),
and `R(F ⋙ G) ≅ RF ⋙ RG` (`CategoryTheory.Functor.rightDerivedFunctorCompIso`). -/
noncomputable def rightDerivedFunctorCompSpectralObjectAbutmentIso
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I))
    (K : DerivedCategory C) (n : ℤ) :
    (rightDerivedFunctorCompSpectralObject F G K).abutment n ≅
      (homologyFunctor E n).obj ((F ⋙ G).rightDerivedFunctor.obj K) :=
  G.rightHyperderivedSpectralObjectAbutmentIso (F.rightDerivedFunctor.obj K) n ≪≫
    (isoWhiskerRight (F.rightDerivedFunctorCompIso G hF).symm (homologyFunctor E n)).app K

/-- The abutment identification for complexes is the identification of the abutment of the
truncation spectral object of `RF(K)` with `Hⁿ(RG(RF(K)))`, followed by the cohomology of the
inverse of `R(F ⋙ G) ≅ RF ⋙ RG` at `K`. -/
lemma rightDerivedFunctorCompSpectralObjectAbutmentIso_hom
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I))
    (K : DerivedCategory C) (n : ℤ) :
    (F.rightDerivedFunctorCompSpectralObjectAbutmentIso G hF K n).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
          (G.rightDerivedFunctor ⋙ homologyFunctor E 0) (F.rightDerivedFunctor.obj K) n).hom ≫
        (homologyFunctor E n).map ((F.rightDerivedFunctorCompIso G hF).inv.app K) := by
  rw [rightDerivedFunctorCompSpectralObjectAbutmentIso, Iso.trans_hom,
    rightHyperderivedSpectralObjectAbutmentIso_hom]
  rfl

/-- The abutment identification for complexes is natural in the complex. -/
@[reassoc]
lemma rightDerivedFunctorCompSpectralObjectAbutmentIso_hom_naturality
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I))
    {K L : DerivedCategory C} (f : K ⟶ L) (n : ℤ) :
    (((rightDerivedFunctorCompSpectralObjectFunctor F G).map f).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (F.rightDerivedFunctorCompSpectralObjectAbutmentIso G hF L n).hom =
    (F.rightDerivedFunctorCompSpectralObjectAbutmentIso G hF K n).hom ≫
      (homologyFunctor E n).map ((F ⋙ G).rightDerivedFunctor.map f) := by
  have he := (isoWhiskerRight (F.rightDerivedFunctorCompIso G hF).symm
    (homologyFunctor E n)).hom.naturality f
  simp only [Functor.comp_map] at he
  simp only [rightDerivedFunctorCompSpectralObjectAbutmentIso,
    rightDerivedFunctorCompSpectralObjectFunctor, Iso.trans_hom, Iso.app_hom, Functor.comp_map]
  rw [reassoc_of% G.rightHyperderivedSpectralObjectAbutmentIso_hom_naturality, Category.assoc, he]

end Complex

end CategoryTheory.Functor
