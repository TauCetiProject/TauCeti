/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.SpectralSequenceAbutment
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage

/-!
# The relative Leray spectral sequence

Let `v : B ⥤ C` and `u : C ⥤ D` be continuous functors between sites `(B, I)`, `(C, J)` and
`(D, K)`, with direct images `g_* = v.sheafPushforwardContinuous` and
`f_* = u.sheafPushforwardContinuous` on abelian sheaves, so that `(g ∘ f)_* = g_* ∘ f_*` is the
direct image along `v ⋙ u`. For an abelian sheaf `F` on `D`, the spectral sequence of the
composite of the right derived functors of `f_*` and `g_*` has page two
`E₂^{p,q} = Rᵖg_* Rᵠf_* F` (`CategoryTheory.Functor.relativeLeraySpectralSequenceSecondPageXIso`),
natural in `F`, and strongly converges to the filtration of its abutment defined by the
truncations of `Rf_* F[0]`
(`CategoryTheory.Functor.relativeLeraySpectralSequenceStrongConvergence`).
When `f_*` has an inverse image `f⁻¹ = u.sheafPullback` preserving finite limits, `f_*` sends
K-injective complexes to K-injective complexes, and the abutment in degree `n` is the higher
direct image `R^n(g ∘ f)_* F` along the composite
(`CategoryTheory.Functor.relativeLerayAbutmentIso`), naturally in `F`. This is the relative
Leray spectral sequence `Rᵖg_* Rᵠf_* F ⇒ R^{p+q}(g ∘ f)_* F`.

Everything is the instance `F = f_*`, `G = g_*` of the spectral sequence of a composite of right
derived functors, `CategoryTheory.Functor.rightDerivedCompSpectralSequence`, with the abutment
`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction` transported along
`(g ∘ f)_* ≅ g_* ∘ f_*` (`CategoryTheory.Functor.sheafPushforwardContinuousComp`).

## Main definitions and results

* `CategoryTheory.Functor.relativeLeraySpectralSequence`: the relative Leray spectral sequence,
  first quadrant, with `relativeLeraySpectralSequenceStrongConvergence`.
* `CategoryTheory.Functor.relativeLeraySpectralSequenceSecondPageXIso`: page two is
  `Rᵖg_* Rᵠf_* F`, with its naturality in `F`.
* `CategoryTheory.Functor.relativeLerayAbutmentIso`: the abutment in degree `n` is
  `Rⁿ(g ∘ f)_* F`, with its naturality in `F`.

## References

* [Stacks Project, Lemma 21.14.7 (Tag 0734)](https://stacks.math.columbia.edu/tag/0734).
-/

public section

open CategoryTheory DerivedCategory Abelian.SpectralObject Limits

universe w w₁ w₂ w₃

namespace CategoryTheory.Functor

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
  (v : B ⥤ C) (u : C ⥤ D)
  (I : GrothendieckTopology B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [v.IsContinuous I J] [u.IsContinuous J K]
  [HasSheafify I AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  [HasSheafify K AddCommGrpCat.{w}]
  [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{w})]
  [HasDerivedCategory.{w₁} (Sheaf K AddCommGrpCat.{w})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{w})]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{w})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
  [HasDerivedCategory.{w₂} (Sheaf J AddCommGrpCat.{w})]
  [TauCeti.HasKInjectiveResolutions (Sheaf J AddCommGrpCat.{w})]
  [HasDerivedCategory.{w₃} (Sheaf I AddCommGrpCat.{w})]

/-- The relative Leray spectral object of `f_* = u.sheafPushforwardContinuous` and
`g_* = v.sheafPushforwardContinuous`, as a functor of the abelian sheaf on `D`: the truncations
of `Rf_* F[0]` under `H⁰ ∘ Rg_*`. -/
noncomputable abbrev relativeLeraySpectralObjectFunctor :
    Sheaf K AddCommGrpCat.{w} ⥤ Abelian.SpectralObject (Sheaf I AddCommGrpCat.{w}) EInt :=
  (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).rightDerivedCompSpectralObjectFunctor
    (v.sheafPushforwardContinuous AddCommGrpCat.{w} I J)

/-- The relative Leray spectral object of an abelian sheaf `F` on `D`. -/
noncomputable abbrev relativeLeraySpectralObject (F : Sheaf K AddCommGrpCat.{w}) :
    Abelian.SpectralObject (Sheaf I AddCommGrpCat.{w}) EInt :=
  (relativeLeraySpectralObjectFunctor v u I J K).obj F

/-- The relative Leray spectral sequence `Rᵖg_* Rᵠf_* F ⇒ R^{p+q}(g ∘ f)_* F` of an abelian sheaf
`F` on `D`, supported in the first quadrant. -/
noncomputable abbrev relativeLeraySpectralSequence (F : Sheaf K AddCommGrpCat.{w}) :=
  (relativeLeraySpectralObject v u I J K F).spectralSequence coreE₂Cohomological

/-- The relative Leray spectral sequence strongly converges in every total degree to the finite
filtration of its abutment defined by the truncations of `Rf_* F[0]`. -/
noncomputable def relativeLeraySpectralSequenceStrongConvergence
    (F : Sheaf K AddCommGrpCat.{w}) :
    (relativeLeraySpectralSequence v u I J K F).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (relativeLeraySpectralObject v u I J K F).filteredAbutment :=
  rightDerivedCompSpectralSequenceStrongConvergence
    (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)
    (v.sheafPushforwardContinuous AddCommGrpCat.{w} I J) F

/-- The degree `p, q` term on page two of the relative Leray spectral sequence is
`Rᵖg_* Rᵠf_* F`. -/
noncomputable def relativeLeraySpectralSequenceSecondPageXIso (F : Sheaf K AddCommGrpCat.{w})
    (p q : ℕ) :
    ((relativeLeraySpectralSequence v u I J K F).page 2).X (p, q) ≅
      (v.sheafHigherDirectImage AddCommGrpCat.{w} I J p).obj
        ((u.sheafHigherDirectImage AddCommGrpCat.{w} J K q).obj F) :=
  rightDerivedCompSpectralSequenceSecondPageXIso
    (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)
    (v.sheafPushforwardContinuous AddCommGrpCat.{w} I J) F p q

omit [EnoughInjectives (Sheaf J AddCommGrpCat.{w})] in
/-- The page-two identification of the relative Leray spectral sequence is natural in the
sheaf. -/
@[reassoc]
lemma relativeLeraySpectralSequenceSecondPageXIso_hom_naturality
    {F G : Sheaf K AddCommGrpCat.{w}} (φ : F ⟶ G) (p q : ℕ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((relativeLeraySpectralObjectFunctor v u I J K).map φ) 2 le_rfl (p, q) ≫
        (relativeLeraySpectralSequenceSecondPageXIso v u I J K G p q).hom =
      (relativeLeraySpectralSequenceSecondPageXIso v u I J K F p q).hom ≫
        (v.sheafHigherDirectImage AddCommGrpCat.{w} I J p).map
          ((u.sheafHigherDirectImage AddCommGrpCat.{w} J K q).map φ) :=
  rightDerivedCompSpectralSequenceSecondPageXIso_hom_naturality
    (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)
    (v.sheafPushforwardContinuous AddCommGrpCat.{w} I J) φ p q

variable [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} J K)] [(v ⋙ u).IsContinuous I K]

/-- If the inverse image `f⁻¹ = u.sheafPullback` preserves finite limits, the abutment in degree
`n` of the relative Leray spectral sequence is the higher direct image `Rⁿ(g ∘ f)_* F` along the
composite `v ⋙ u` (Stacks, Lemma 21.14.7 (0734)). -/
noncomputable def relativeLerayAbutmentIso (F : Sheaf K AddCommGrpCat.{w}) (n : ℕ) :
    (relativeLeraySpectralObject v u I J K F).abutment n ≅
      ((v ⋙ u).sheafHigherDirectImage AddCommGrpCat.{w} I K n).obj F :=
  rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction
      (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)
      (v.sheafPushforwardContinuous AddCommGrpCat.{w} I J)
      (u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K) F n ≪≫
    (NatIso.rightDerived (sheafPushforwardContinuousComp v u AddCommGrpCat.{w} I J K) n).app F

omit [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{w})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{w})] in
/-- The abutment identification of the relative Leray spectral sequence is natural in the
sheaf. -/
@[reassoc]
lemma relativeLerayAbutmentIso_hom_naturality {F G : Sheaf K AddCommGrpCat.{w}} (φ : F ⟶ G)
    (n : ℕ) :
    (((relativeLeraySpectralObjectFunctor v u I J K).map φ).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (relativeLerayAbutmentIso v u I J K G n).hom =
      (relativeLerayAbutmentIso v u I J K F n).hom ≫
        ((v ⋙ u).sheafHigherDirectImage AddCommGrpCat.{w} I K n).map φ := by
  let e := NatIso.rightDerived (sheafPushforwardContinuousComp v u AddCommGrpCat.{w} I J K) n
  simp only [relativeLerayAbutmentIso, Iso.trans_hom, Iso.app_hom,
    rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction_eq, Category.assoc]
  refine (rightDerivedCompSpectralObjectAbutmentIso_hom_naturality_assoc
    (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)
    (v.sheafPushforwardContinuous AddCommGrpCat.{w} I J) _ φ n (e.hom.app G)).trans ?_
  exact congrArg _ (e.hom.naturality φ)

end CategoryTheory.Functor
