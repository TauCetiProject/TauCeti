/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.SpectralSequenceAbutment
public import TauCeti.CategoryTheory.Abelian.RightDerived.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage

/-!
# The relative Leray spectral sequence

Let `v : B ⥤ C` and `u : C ⥤ D` be continuous functors between sites `(B, I)`, `(C, J)` and
`(D, K)`, and let `A` be an abelian category (for instance `A = AddCommGrpCat`, or modules over
a ring). Write `g_* = v.sheafPushforwardContinuous` and `f_* = u.sheafPushforwardContinuous` for
the direct images on `A`-valued sheaves, so that `(g ∘ f)_* = g_* ∘ f_*` is the direct image
along `v ⋙ u`. For a sheaf `F` on `D`, the spectral sequence of the
composite of the right derived functors of `f_*` and `g_*` has page two
`E₂^{p,q} = Rᵖg_* Rᵠf_* F` (`CategoryTheory.Functor.relativeLeraySpectralSequenceSecondPageXIso`),
natural in `F`, and strongly converges to the filtration of its abutment defined by the
truncations of `Rf_* F[0]`
(`CategoryTheory.Functor.relativeLeraySpectralSequenceStrongConvergence`).
When `f_*` has an inverse image `f⁻¹ = u.sheafPullback` preserving finite limits, `f_*` sends
K-injective complexes to K-injective complexes, and the abutment in degree `n` is the higher
direct image `R^n(g ∘ f)_* F` along the composite
(`CategoryTheory.Functor.relativeLeraySpectralObjectAbutmentIso`), naturally in `F`. This is the
relative Leray spectral sequence `Rᵖg_* Rᵠf_* F ⇒ R^{p+q}(g ∘ f)_* F`.

Everything is the instance `F = f_*`, `G = g_*` of the spectral sequence of a composite of right
derived functors, `CategoryTheory.Functor.rightDerivedCompSpectralSequence`, with the abutment
`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction` transported along
`(g ∘ f)_* ≅ g_* ∘ f_*` (`CategoryTheory.Functor.sheafPushforwardContinuousComp`).

## Main definitions and results

* `CategoryTheory.Functor.relativeLeraySpectralSequence`: the relative Leray spectral sequence,
  first quadrant, with `relativeLeraySpectralSequenceStrongConvergence`.
* `CategoryTheory.Functor.relativeLeraySpectralSequenceSecondPageXIso`: page two is
  `Rᵖg_* Rᵠf_* F`, with its naturality in `F`.
* `CategoryTheory.Functor.relativeLeraySpectralObjectAbutmentIso`: the abutment in degree `n` is
  `Rⁿ(g ∘ f)_* F` when `u.sheafPullback` preserves finite limits, with its explicit form
  (`relativeLeraySpectralObjectAbutmentIso_hom`) and its naturality in `F`.

## References

* [Stacks Project, Lemma 21.14.7 (Tag 0734)](https://stacks.math.columbia.edu/tag/0734).
-/

public section

open CategoryTheory DerivedCategory Abelian.SpectralObject Limits

universe w₁ w₂ w₃

namespace CategoryTheory.Functor

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
  (v : B ⥤ C) (u : C ⥤ D) (A : Type*) [Category* A] [Abelian A]
  (I : GrothendieckTopology B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [v.IsContinuous I J] [u.IsContinuous J K] [HasSheafify I A] [HasSheafify J A] [HasSheafify K A]
  [HasInjectiveResolutions (Sheaf K A)]
  [HasDerivedCategory.{w₁} (Sheaf K A)]
  [TauCeti.HasKInjectiveResolutions (Sheaf K A)]
  [HasInjectiveResolutions (Sheaf J A)]
  [EnoughInjectives (Sheaf J A)]
  [HasDerivedCategory.{w₂} (Sheaf J A)]
  [TauCeti.HasKInjectiveResolutions (Sheaf J A)]
  [HasDerivedCategory.{w₃} (Sheaf I A)]

/-- The relative Leray spectral object of `f_* = u.sheafPushforwardContinuous` and
`g_* = v.sheafPushforwardContinuous`, as a functor of the sheaf on `D`: the truncations
of `Rf_* F[0]` under `H⁰ ∘ Rg_*`. -/
noncomputable abbrev relativeLeraySpectralObjectFunctor :
    Sheaf K A ⥤ Abelian.SpectralObject (Sheaf I A) EInt :=
  (u.sheafPushforwardContinuous A J K).rightDerivedCompSpectralObjectFunctor
    (v.sheafPushforwardContinuous A I J)

/-- The relative Leray spectral object of a sheaf `F` on `D`. -/
noncomputable abbrev relativeLeraySpectralObject (F : Sheaf K A) :
    Abelian.SpectralObject (Sheaf I A) EInt :=
  (relativeLeraySpectralObjectFunctor v u A I J K).obj F

/-- The relative Leray spectral sequence of a sheaf `F` on `D`, supported in the first quadrant:
its page two is `Rᵖg_* Rᵠf_* F` (`relativeLeraySpectralSequenceSecondPageXIso`), and it converges
to the abutment of `relativeLeraySpectralObject`. When `u.sheafPullback` preserves finite limits,
this abutment is `R^{p+q}(g ∘ f)_* F` (`relativeLeraySpectralObjectAbutmentIso`). -/
noncomputable abbrev relativeLeraySpectralSequence (F : Sheaf K A) :=
  (relativeLeraySpectralObject v u A I J K F).spectralSequence coreE₂Cohomological

/-- The relative Leray spectral sequence strongly converges in every total degree to the finite
filtration of its abutment defined by the truncations of `Rf_* F[0]`. -/
noncomputable def relativeLeraySpectralSequenceStrongConvergence
    (F : Sheaf K A) :
    (relativeLeraySpectralSequence v u A I J K F).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ
      (relativeLeraySpectralObject v u A I J K F).filteredAbutment :=
  rightDerivedCompSpectralSequenceStrongConvergence
    (u.sheafPushforwardContinuous A J K)
    (v.sheafPushforwardContinuous A I J) F

/-- The degree `p, q` term on page two of the relative Leray spectral sequence is
`Rᵖg_* Rᵠf_* F`. -/
noncomputable def relativeLeraySpectralSequenceSecondPageXIso (F : Sheaf K A)
    (p q : ℕ) :
    ((relativeLeraySpectralSequence v u A I J K F).page 2).X (p, q) ≅
      (v.sheafHigherDirectImage A I J p).obj
        ((u.sheafHigherDirectImage A J K q).obj F) :=
  rightDerivedCompSpectralSequenceSecondPageXIso
    (u.sheafPushforwardContinuous A J K)
    (v.sheafPushforwardContinuous A I J) F p q

omit [EnoughInjectives (Sheaf J A)] in
/-- The page-two identification of the relative Leray spectral sequence is natural in the
sheaf. -/
@[reassoc]
lemma relativeLeraySpectralSequenceSecondPageXIso_hom_naturality
    {F G : Sheaf K A} (φ : F ⟶ G) (p q : ℕ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((relativeLeraySpectralObjectFunctor v u A I J K).map φ) 2 le_rfl (p, q) ≫
        (relativeLeraySpectralSequenceSecondPageXIso v u A I J K G p q).hom =
      (relativeLeraySpectralSequenceSecondPageXIso v u A I J K F p q).hom ≫
        (v.sheafHigherDirectImage A I J p).map
          ((u.sheafHigherDirectImage A J K q).map φ) :=
  rightDerivedCompSpectralSequenceSecondPageXIso_hom_naturality
    (u.sheafPushforwardContinuous A J K)
    (v.sheafPushforwardContinuous A I J) φ p q

variable [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback A J K)] [(v ⋙ u).IsContinuous I K]

/-- If the inverse image `f⁻¹ = u.sheafPullback` preserves finite limits, the abutment in degree
`n` of the relative Leray spectral sequence is the higher direct image `Rⁿ(g ∘ f)_* F` along the
composite `v ⋙ u` (Stacks, Lemma 21.14.7 (0734)). -/
noncomputable def relativeLeraySpectralObjectAbutmentIso (F : Sheaf K A) (n : ℕ) :
    (relativeLeraySpectralObject v u A I J K F).abutment n ≅
      ((v ⋙ u).sheafHigherDirectImage A I K n).obj F :=
  rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction
      (u.sheafPushforwardContinuous A J K)
      (v.sheafPushforwardContinuous A I J)
      (u.sheafAdjunctionContinuous A J K) F n ≪≫
    (NatIso.rightDerived (sheafPushforwardContinuousComp v u A I J K) n).app F

omit [HasInjectiveResolutions (Sheaf J A)] [EnoughInjectives (Sheaf J A)] in
/-- The abutment identification of the relative Leray spectral sequence is the identification of
the abutment of the composite spectral sequence with `Rⁿ(g_* ∘ f_*) F`
(`rightDerivedCompHomologyIso`), followed by `Rⁿ(g_* ∘ f_*) ≅ Rⁿ(g ∘ f)_*`. -/
lemma relativeLeraySpectralObjectAbutmentIso_hom (F : Sheaf K A) (n : ℕ) :
    (relativeLeraySpectralObjectAbutmentIso v u A I J K F n).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
          ((v.sheafPushforwardContinuous A I J).rightDerivedFunctor ⋙ homologyFunctor _ 0)
          ((u.sheafPushforwardContinuous A J K).rightDerivedFunctor.obj
            ((singleFunctor _ 0).obj F)) n).hom ≫
        ((u.sheafPushforwardContinuous A J K).rightDerivedCompHomologyIso
          (v.sheafPushforwardContinuous A I J)
          (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction
            (u.sheafAdjunctionContinuous A J K) I) n).inv.app F ≫
        (NatIso.rightDerived (sheafPushforwardContinuousComp v u A I J K) n).hom.app F := by
  rw [relativeLeraySpectralObjectAbutmentIso, Iso.trans_hom,
    rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction_eq,
    rightDerivedCompSpectralObjectAbutmentIso_hom, Iso.app_hom]
  exact Category.assoc _ _ _

omit [HasInjectiveResolutions (Sheaf J A)]
  [EnoughInjectives (Sheaf J A)] in
/-- The abutment identification of the relative Leray spectral sequence is natural in the
sheaf. -/
@[reassoc]
lemma relativeLeraySpectralObjectAbutmentIso_hom_naturality {F G : Sheaf K A} (φ : F ⟶ G)
    (n : ℕ) :
    (((relativeLeraySpectralObjectFunctor v u A I J K).map φ).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (relativeLeraySpectralObjectAbutmentIso v u A I J K G n).hom =
      (relativeLeraySpectralObjectAbutmentIso v u A I J K F n).hom ≫
        ((v ⋙ u).sheafHigherDirectImage A I K n).map φ := by
  let e := NatIso.rightDerived (sheafPushforwardContinuousComp v u A I J K) n
  simp only [relativeLeraySpectralObjectAbutmentIso, Iso.trans_hom, Iso.app_hom,
    rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction_eq, Category.assoc]
  refine (rightDerivedCompSpectralObjectAbutmentIso_hom_naturality_assoc
    (u.sheafPushforwardContinuous A J K)
    (v.sheafPushforwardContinuous A I J) _ φ n (e.hom.app G)).trans ?_
  exact congrArg _ (e.hom.naturality φ)

end CategoryTheory.Functor
