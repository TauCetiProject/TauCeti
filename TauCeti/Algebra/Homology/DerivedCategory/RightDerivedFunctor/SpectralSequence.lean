/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.SpectralObject
public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence

/-!
# The spectral sequence of a composite of right derived functors

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories with
K-injective replacements. For an object `X` of `C`, apply the cohomological functor
`H⁰ ∘ RG` to the truncations of `RF(X[0])` for the canonical t-structure. The resulting
spectral object is first quadrant, since `RF(X[0])` lies in `D^{≥0}` and `RG` is left t-exact
(`CategoryTheory.Functor.isGE_rightDerivedFunctor_obj`). Its spectral sequence has page

`E₂^{p,q} = RᵖG(RᵠF(X)) ⇒ H^{p+q}(RG(RF(X[0])))`

(`CategoryTheory.Functor.rightDerivedCompSpectralSequenceSecondPageXIso`), naturally in `X`,
and it strongly converges to the filtration of the abutment defined by the truncations of
`RF(X[0])`.

For direct images `f_*`, `g_*` of sheaves along morphisms of sites this is the relative form
`Rᵖg_* Rᵠf_* F ⇒ H^{p+q}(Rg_*(Rf_* F))` of the Leray spectral sequence; identifying the
abutment with `R^{p+q}(g ∘ f)_* F` needs the composite of the derived functors,
`R(g ∘ f)_* ≅ Rg_* ∘ Rf_*`.

## Main definitions and results

* `CategoryTheory.Functor.rightDerivedCompSpectralObject`: the spectral object, functorial in
  `X` through `CategoryTheory.Functor.rightDerivedCompSpectralObjectFunctor`.
* `CategoryTheory.Functor.rightDerivedCompSpectralSequence`: its spectral sequence, first
  quadrant, with `rightDerivedCompSpectralSequenceStrongConvergence`.
* `CategoryTheory.Functor.rightDerivedCompSpectralSequenceSecondPageXIso`: the page-two terms
  `RᵖG(RᵠF(X))`, with their naturality in `X`, through
  `CategoryTheory.Functor.singleFunctorCompRightDerivedFunctorHomologyShiftIso`, which identifies
  the `p`th shift of `H⁰ ∘ RG` on objects in degree `0` with `RᵖG`.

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
  singleFunctor C 0 ⋙ F.rightDerivedFunctor ⋙ TStructure.t.spectralObjectFunctor ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (G.rightDerivedFunctor ⋙ homologyFunctor E 0) EInt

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
instance (X : C) : (rightDerivedCompSpectralObject F G X).IsFirstQuadrant := by
  have : TStructure.t.IsGE (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) 0 :=
    F.isGE_rightDerivedFunctor_obj_singleFunctor_obj X
  exact TStructure.t.isFirstQuadrant_mapHomologicalFunctor_spectralObject _
    (G.isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE) _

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
  (rightDerivedCompSpectralObject F G X).strongConvergenceOfHasConvergenceBounds Set.univ
    (fun n _ ↦ ⟨min 0 (n + 1), n + 1,
      (rightDerivedCompSpectralObject F G X).hasConvergenceBounds_of_isFirstQuadrant n⟩)

omit [EnoughInjectives D] in
/-- On complexes concentrated in degree `0`, the `p`th shift of `H⁰ ∘ RG` (for the composite
shift sequence, whose `p`th term is `RG ⋙ homologyFunctor E p`) is the classical right derived
functor `RᵖG`. -/
noncomputable def singleFunctorCompRightDerivedFunctorHomologyShiftIso (p : ℕ) :
    singleFunctor D 0 ⋙ (G.rightDerivedFunctor ⋙ homologyFunctor E 0).shift (p : ℤ) ≅
      G.rightDerived p :=
  G.rightDerivedFunctorHomologyIso p

/-- The degree `p, q` term on page `2` of the spectral sequence of a composite of right derived
functors is `RᵖG(RᵠF(X))`. -/
noncomputable def rightDerivedCompSpectralSequenceSecondPageXIso (X : C) (p q : ℕ) :
    ((rightDerivedCompSpectralSequence F G X).page 2).X (p, q) ≅
      (G.rightDerived p).obj ((F.rightDerived q).obj X) :=
  spectralSequenceFirstPageXIso (G.rightDerivedFunctor ⋙ homologyFunctor E 0) _ p q ≪≫
    ((G.rightDerivedFunctor ⋙ homologyFunctor E 0).shift (p : ℤ)).mapIso
      ((singleFunctor D 0).mapIso ((F.rightDerivedFunctorHomologyIso q).app X)) ≪≫
    (G.singleFunctorCompRightDerivedFunctorHomologyShiftIso p).app _

omit [EnoughInjectives D] in
/-- The page-two identification is the page-two term of the truncation spectral object,
followed by the identifications of the cohomology of `RF(X[0])` and of
`RG(RᵠF(X)[0])` with the classical right derived functors. -/
lemma rightDerivedCompSpectralSequenceSecondPageXIso_hom (X : C) (p q : ℕ) :
    (rightDerivedCompSpectralSequenceSecondPageXIso F G X p q).hom =
      (spectralSequenceFirstPageXIso (G.rightDerivedFunctor ⋙ homologyFunctor E 0)
          (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) p q).hom ≫
        ((G.rightDerivedFunctor ⋙ homologyFunctor E 0).shift (p : ℤ)).map
          ((singleFunctor D 0).map ((F.rightDerivedFunctorHomologyIso q).hom.app X)) ≫
        (G.singleFunctorCompRightDerivedFunctorHomologyShiftIso p).hom.app _ := by
  rfl

omit [EnoughInjectives D] in
/-- The page-two identification commutes with morphisms in `C`. -/
@[reassoc]
lemma rightDerivedCompSpectralSequenceSecondPageXIso_hom_naturality {X Y : C} (f : X ⟶ Y)
    (p q : ℕ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((rightDerivedCompSpectralObjectFunctor F G).map f) 2 le_rfl (p, q) ≫
        (rightDerivedCompSpectralSequenceSecondPageXIso F G Y p q).hom =
      (rightDerivedCompSpectralSequenceSecondPageXIso F G X p q).hom ≫
        (G.rightDerived p).map ((F.rightDerived q).map f) := by
  let H := G.rightDerivedFunctor ⋙ homologyFunctor E 0
  let g := F.rightDerivedFunctor.map ((singleFunctor C 0).map f)
  have hpage := spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom H g (p : ℤ) (q : ℤ)
  have hcoh := congrArg (H.shift (p : ℤ)).map
    (congrArg (singleFunctor D 0).map ((F.rightDerivedFunctorHomologyIso q).hom.naturality f))
  have hG := (G.singleFunctorCompRightDerivedFunctorHomologyShiftIso p).hom.naturality
    ((F.rightDerived q).map f)
  simp only [Functor.comp_map, Functor.map_comp] at hcoh hG
  simp only [rightDerivedCompSpectralSequenceSecondPageXIso_hom,
    rightDerivedCompSpectralObjectFunctor, Functor.comp_map, Category.assoc]
  rw [reassoc_of% hpage, reassoc_of% hcoh, hG]

end CategoryTheory.Functor
