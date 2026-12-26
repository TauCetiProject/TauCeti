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

The same construction applies to a complex `K` in `D(C)` in place of `X[0]`: the truncations of
`RF(K)` under `H⁰ ∘ RG` give the spectral sequence

`E₂^{p,q} = RᵖG(Hᵠ(RF(K))) ⇒ H^{p+q}(RG(RF(K)))`

(`CategoryTheory.Functor.rightDerivedFunctorCompSpectralSequence`), natural in `K`. For `K ≥ a`
it strongly converges (`rightDerivedFunctorCompSpectralSequenceStrongConvergence`), and it is
first quadrant when `K ≥ 0`. Its abutment is identified with `H^{p+q}(R(F ⋙ G)(K))` in
`CategoryTheory.Functor.rightDerivedFunctorCompSpectralObjectAbutmentIso`.

## Main definitions and results

* `CategoryTheory.Functor.rightDerivedCompSpectralObject`: the spectral object, functorial in
  `X` through `CategoryTheory.Functor.rightDerivedCompSpectralObjectFunctor`.
* `CategoryTheory.Functor.rightDerivedCompSpectralSequence`: its spectral sequence, first
  quadrant, with `rightDerivedCompSpectralSequenceStrongConvergence`.
* `CategoryTheory.Functor.rightDerivedCompSpectralSequenceSecondPageXIso`: the page-two terms
  `RᵖG(RᵠF(X))`, with their naturality in `X`.
* `CategoryTheory.Functor.rightDerivedFunctorCompSpectralSequence`: the spectral sequence of a
  complex `K`, with `rightDerivedFunctorCompSpectralSequenceStrongConvergence` for `K ≥ a` and
  the page-two terms `RᵖG(Hᵠ(RF(K)))` in `rightDerivedFunctorCompSpectralSequenceSecondPageXIso`.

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

/-! ### Complexes bounded below -/

section Complex

/-- The spectral object of the truncations of `RF(K)` under `H⁰ ∘ RG`, as a functor of the
complex `K` in `D(C)`. Precomposed with `X ↦ X[0]` it is `rightDerivedCompSpectralObjectFunctor`
(`singleFunctor_comp_rightDerivedFunctorCompSpectralObjectFunctor`). -/
noncomputable abbrev rightDerivedFunctorCompSpectralObjectFunctor :
    DerivedCategory C ⥤ Abelian.SpectralObject E EInt :=
  F.rightDerivedFunctor ⋙ TStructure.t.spectralObjectFunctor ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (G.rightDerivedFunctor ⋙ homologyFunctor E 0) EInt

/-- The spectral object of the truncations of `RF(K)` under `H⁰ ∘ RG`, for a complex `K` in
`D(C)`. -/
noncomputable abbrev rightDerivedFunctorCompSpectralObject (K : DerivedCategory C) :
    Abelian.SpectralObject E EInt :=
  (rightDerivedFunctorCompSpectralObjectFunctor F G).obj K

omit [HasInjectiveResolutions C] [HasInjectiveResolutions D] [EnoughInjectives D] in
/-- On an object `X` of `C` placed in degree `0`, the spectral object of a composite for
complexes is the spectral object `rightDerivedCompSpectralObject F G X` of a composite for
objects. -/
lemma singleFunctor_comp_rightDerivedFunctorCompSpectralObjectFunctor :
    singleFunctor C 0 ⋙ rightDerivedFunctorCompSpectralObjectFunctor F G =
      rightDerivedCompSpectralObjectFunctor F G :=
  (rfl)

/-- The cohomological spectral sequence `E₂^{p,q} = RᵖG(Hᵠ(RF(K))) ⇒ H^{p+q}(RG(RF(K)))` of a
composite of right derived functors on a complex `K` in `D(C)`. -/
noncomputable abbrev rightDerivedFunctorCompSpectralSequence (K : DerivedCategory C) :=
  (rightDerivedFunctorCompSpectralObject F G K).spectralSequence coreE₂Cohomological

variable [EnoughInjectives C]

omit [HasInjectiveResolutions D] [EnoughInjectives D] in
/-- For `K ≥ 0` the spectral object of a composite is first quadrant: `RF(K)` lies in `D^{≥0}`
and `H⁰ ∘ RG` vanishes on `D^{≥1}`. -/
instance (K : DerivedCategory C) [K.IsGE 0] :
    (rightDerivedFunctorCompSpectralObject F G K).IsFirstQuadrant :=
  have : TStructure.t.IsGE (F.rightDerivedFunctor.obj K) 0 :=
    F.isGE_rightDerivedFunctor_obj K 0
  TStructure.t.isFirstQuadrant_mapHomologicalFunctor_spectralObject _
    G.isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE _

omit [HasInjectiveResolutions C] [HasInjectiveResolutions D] [EnoughInjectives D] in
/-- **Strong convergence for a complex bounded below.** For `K ≥ a`, the spectral sequence of a
composite of right derived functors strongly converges in every total degree `n` to the finite
filtration of `H^n(RG(RF(K)))` defined by the truncations of `RF(K)`. -/
noncomputable def rightDerivedFunctorCompSpectralSequenceStrongConvergence (K : DerivedCategory C)
    (a : ℤ) [K.IsGE a] :
    (rightDerivedFunctorCompSpectralSequence F G K).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (rightDerivedFunctorCompSpectralObject F G K).filteredAbutment :=
  have : TStructure.t.IsGE (F.rightDerivedFunctor.obj K) a :=
    F.isGE_rightDerivedFunctor_obj K a
  (rightDerivedFunctorCompSpectralObject F G K).strongConvergenceOfHasConvergenceBounds Set.univ
    fun n _ ↦ ⟨_, _, TStructure.t.hasConvergenceBounds_mapHomologicalFunctor_spectralObject _
      G.isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE _ (a := a) n⟩

omit [EnoughInjectives C]

omit [HasInjectiveResolutions C] [EnoughInjectives D] in
/-- The degree `p, q` term on page `2` of the spectral sequence of a composite on a complex `K`
is `RᵖG(Hᵠ(RF(K)))`. The `p`th shift of `H⁰ ∘ RG` (for the composite shift sequence) is
`RG ⋙ homologyFunctor E p`, so `rightDerivedFunctorHomologyIso` identifies it with `RᵖG` on
objects in degree `0`. Only `p ≥ 0` is needed, the terms with `p < 0` vanishing
(`isZero_rightDerivedFunctorCompSpectralSequence_page_two_X_of_neg`), while `q` ranges over the
integers since `K` need not lie in `D^{≥0}`. -/
noncomputable def rightDerivedFunctorCompSpectralSequenceSecondPageXIso (K : DerivedCategory C)
    (p : ℕ) (q : ℤ) :
    ((rightDerivedFunctorCompSpectralSequence F G K).page 2).X (p, q) ≅
      (G.rightDerived p).obj ((homologyFunctor D q).obj (F.rightDerivedFunctor.obj K)) :=
  spectralSequenceFirstPageXIso (G.rightDerivedFunctor ⋙ homologyFunctor E 0)
      (F.rightDerivedFunctor.obj K) p q ≪≫
    (G.rightDerivedFunctorHomologyIso p).app _

omit [HasInjectiveResolutions C] [EnoughInjectives D] in
/-- The page-two identification for complexes is the page-two term of the truncation spectral
object of `RF(K)`, followed by the identification `Hᵖ(RG(M[0])) ≅ RᵖG(M)`. -/
lemma rightDerivedFunctorCompSpectralSequenceSecondPageXIso_hom (K : DerivedCategory C) (p : ℕ)
    (q : ℤ) :
    (rightDerivedFunctorCompSpectralSequenceSecondPageXIso F G K p q).hom =
      (spectralSequenceFirstPageXIso (G.rightDerivedFunctor ⋙ homologyFunctor E 0)
          (F.rightDerivedFunctor.obj K) p q).hom ≫
        (G.rightDerivedFunctorHomologyIso p).hom.app _ :=
  (rfl)

omit [HasInjectiveResolutions C] [EnoughInjectives D] in
/-- The page-two identification for complexes commutes with morphisms in `D(C)`. -/
@[reassoc]
lemma rightDerivedFunctorCompSpectralSequenceSecondPageXIso_hom_naturality
    {K L : DerivedCategory C} (f : K ⟶ L) (p : ℕ) (q : ℤ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((rightDerivedFunctorCompSpectralObjectFunctor F G).map f) 2 le_rfl (p, q) ≫
        (rightDerivedFunctorCompSpectralSequenceSecondPageXIso F G L p q).hom =
      (rightDerivedFunctorCompSpectralSequenceSecondPageXIso F G K p q).hom ≫
        (G.rightDerived p).map ((homologyFunctor D q).map (F.rightDerivedFunctor.map f)) := by
  have hpage := spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom
    (G.rightDerivedFunctor ⋙ homologyFunctor E 0) (F.rightDerivedFunctor.map f) (p : ℤ) q
  have he := (G.rightDerivedFunctorHomologyIso p).hom.naturality
    ((homologyFunctor D q).map (F.rightDerivedFunctor.map f))
  simp only [Functor.comp_map] at he
  simp only [rightDerivedFunctorCompSpectralSequenceSecondPageXIso_hom, Functor.comp_map]
  -- `erw` identifies the `p`th shift of `H⁰ ∘ RG` in `hpage` with `RG ⋙ homologyFunctor E p`,
  -- the functor through which `he` is stated.
  erw [reassoc_of% hpage, he]
  exact (Category.assoc _ _ _).symm

omit [HasInjectiveResolutions C] [EnoughInjectives D] in
/-- The terms `E₂^{p,q}` with `p < 0` of the spectral sequence of a composite on a complex
vanish: `E₂^{p,q} = Hᵖ(RG(Hᵠ(RF(K))[0]))` and `RG` sends an object in degree `0` to `D^{≥0}`. -/
lemma isZero_rightDerivedFunctorCompSpectralSequence_page_two_X_of_neg (K : DerivedCategory C)
    {p : ℤ} (hp : p < 0) (q : ℤ) :
    IsZero (((rightDerivedFunctorCompSpectralSequence F G K).page 2).X (p, q)) :=
  have := G.isGE_rightDerivedFunctor_obj_singleFunctor_obj
    ((homologyFunctor D q).obj (F.rightDerivedFunctor.obj K))
  (isZero_of_isGE _ 0 p hp).of_iso
    (spectralSequenceFirstPageXIso (G.rightDerivedFunctor ⋙ homologyFunctor E 0)
      (F.rightDerivedFunctor.obj K) p q)

end Complex

end CategoryTheory.Functor
