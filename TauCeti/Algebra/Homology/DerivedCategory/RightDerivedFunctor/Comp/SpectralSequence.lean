/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.SpectralSequence
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure

/-!
# The spectral sequence of a composite of right derived functors

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories with
K-injective replacements. For an object `X` of `C`, apply the cohomological functor
`H⁰ ∘ RG` to the truncations of `RF(X[0])` for the canonical t-structure: this is the spectral
object `CategoryTheory.Functor.rightDerivedSpectralObject` for `H = H⁰ ∘ RG`. It is first
quadrant, since `RF(X[0])` lies in `D^{≥0}` and `RG` is left t-exact
(`CategoryTheory.Functor.isGE_rightDerivedFunctor_obj`). Its spectral sequence has page

`E₂^{p,q} = RᵖG(RᵠF(X)) ⇒ H^{p+q}(RG(RF(X[0])))`

(`CategoryTheory.Functor.rightDerivedCompSpectralSequenceSecondPageXIso`), naturally in `X`,
and it strongly converges to the filtration of the abutment defined by the truncations of
`RF(X[0])`.

For direct images `f_*`, `g_*` of sheaves along morphisms of sites this is the relative form
`Rᵖg_* Rᵠf_* F ⇒ H^{p+q}(Rg_*(Rf_* F))` of the Leray spectral sequence. The abutment is
identified with `R^{p+q}(g ∘ f)_* F` in
`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIso`, through the composite
isomorphism `CategoryTheory.Functor.rightDerivedCompHomologyIso`.

## Main definitions and results

* `CategoryTheory.Functor.rightDerivedCompSpectralObject`: the spectral object, functorial in
  `X` through `CategoryTheory.Functor.rightDerivedCompSpectralObjectFunctor`.
* `CategoryTheory.Functor.rightDerivedCompSpectralSequence`: its spectral sequence, first
  quadrant, with `rightDerivedCompSpectralSequenceStrongConvergence`.
* `CategoryTheory.Functor.rightDerivedCompSpectralSequenceSecondPageXIso`: the page-two terms
  `RᵖG(RᵠF(X))`, with their naturality in `X`.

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
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasInjectiveResolutions D] [EnoughInjectives D]
  [HasDerivedCategory.{w'} D] [TauCeti.HasKInjectiveResolutions D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- The spectral object of the truncations of `RF(X[0])` under `H⁰ ∘ RG`, as a functor of
`X`. -/
noncomputable abbrev rightDerivedCompSpectralObjectFunctor :
    C ⥤ Abelian.SpectralObject E EInt :=
  F.rightDerivedSpectralObjectFunctor (G.rightDerivedFunctor ⋙ homologyFunctor E 0)

/-- The spectral object of the truncations of `RF(X[0])` under `H⁰ ∘ RG`. -/
noncomputable abbrev rightDerivedCompSpectralObject (X : C) :
    Abelian.SpectralObject E EInt :=
  (rightDerivedCompSpectralObjectFunctor F G).obj X

omit [HasInjectiveResolutions D] in
/-- The functor `H⁰ ∘ RG` vanishes on complexes in `D^{≥1}`, as `RG` is left t-exact. -/
lemma isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE (Y : DerivedCategory D)
    (hY : TStructure.t.IsGE Y 1) :
    IsZero ((G.rightDerivedFunctor ⋙ homologyFunctor E 0).obj Y) := by
  have : Y.IsGE 1 := hY
  exact (G.rightDerivedFunctor.obj Y).isZero_of_isGE 1 0 (by lia)

/-- The spectral object of a composite of right derived functors is first quadrant: `RF(X[0])`
lies in `D^{≥0}` and `H⁰ ∘ RG` vanishes on `D^{≥1}`. -/
instance (X : C) : (rightDerivedCompSpectralObject F G X).IsFirstQuadrant :=
  F.isFirstQuadrant_rightDerivedSpectralObject _
    G.isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE X

/-- The cohomological spectral sequence of a composite of right derived functors, supported in
the first quadrant. -/
noncomputable abbrev rightDerivedCompSpectralSequence (X : C) :=
  (rightDerivedCompSpectralObject F G X).spectralSequence coreE₂Cohomological

/-- The spectral sequence of a composite of right derived functors strongly converges in every
total degree to the finite filtration of `H^n(RG(RF(X[0])))` defined by the truncations of
`RF(X[0])`. -/
noncomputable def rightDerivedCompSpectralSequenceStrongConvergence (X : C) :
    (rightDerivedCompSpectralSequence F G X).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (rightDerivedCompSpectralObject F G X).filteredAbutment :=
  F.rightDerivedSpectralSequenceStrongConvergence _ X

/-- The degree `p, q` term on page `2` of the spectral sequence of a composite of right derived
functors is `RᵖG(RᵠF(X))`. The `p`th shift of `H⁰ ∘ RG` (for the composite shift sequence) is
`RG ⋙ homologyFunctor E p`, so `rightDerivedFunctorHomologyIso` identifies it with `RᵖG` on
objects in degree `0`. -/
noncomputable def rightDerivedCompSpectralSequenceSecondPageXIso (X : C) (p q : ℕ) :
    ((rightDerivedCompSpectralSequence F G X).page 2).X (p, q) ≅
      (G.rightDerived p).obj ((F.rightDerived q).obj X) :=
  F.rightDerivedSpectralSequenceSecondPageXIso (H := G.rightDerivedFunctor ⋙ homologyFunctor E 0)
    X p q (G.rightDerivedFunctorHomologyIso p)

omit [EnoughInjectives D] in
/-- The page-two identification commutes with morphisms in `C`. -/
@[reassoc]
lemma rightDerivedCompSpectralSequenceSecondPageXIso_hom_naturality {X Y : C} (f : X ⟶ Y)
    (p q : ℕ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((rightDerivedCompSpectralObjectFunctor F G).map f) 2 le_rfl (p, q) ≫
        (rightDerivedCompSpectralSequenceSecondPageXIso F G Y p q).hom =
      (rightDerivedCompSpectralSequenceSecondPageXIso F G X p q).hom ≫
        (G.rightDerived p).map ((F.rightDerived q).map f) :=
  F.rightDerivedSpectralSequenceSecondPageXIso_hom_naturality
    (H := G.rightDerivedFunctor ⋙ homologyFunctor E 0) f p q (G.rightDerivedFunctorHomologyIso p)

end CategoryTheory.Functor
