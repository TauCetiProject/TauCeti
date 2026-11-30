/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.SpectralObject
public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence

/-!
# The spectral object for Leray cohomology

Apply derived global sections to the truncations of `Rf_* F[0]`, the total derived
pushforward of a sheaf in degree zero. The resulting first-quadrant spectral object
has page `E₂^{p,q} = Hᵖ(C, Rᵠf_* F)`. For an exact inverse image carrying constant sheaves
to constant sheaves, the filtered abutment is naturally identified with the cohomology of
`F` on the source site.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732).
-/

public section

open CategoryTheory Functor DerivedCategory Triangulated Abelian.SpectralObject

namespace CategoryTheory.Sheaf

universe v w

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}]
  [HasSheafify K AddCommGrpCat.{v}]
  [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]

/-- Derived global sections, before shifting, are represented by the constant integral sheaf
placed in degree zero. -/
noncomputable def derivedGlobalSections :
    DerivedCategory (Sheaf J AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{w} :=
  preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))))

noncomputable instance : (derivedGlobalSections (J := J)).IsHomological :=
  inferInstanceAs (preadditiveCoyoneda.obj _).IsHomological

noncomputable instance : (derivedGlobalSections (J := J)).ShiftSequence ℤ :=
  Functor.ShiftSequence.tautological _ _

variable (pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v}) [pf.Additive]

/-- The Leray spectral object is functorial in the coefficient sheaf. -/
noncomputable abbrev leraySpectralObjectFunctor :
    Sheaf K AddCommGrpCat.{v} ⥤ Abelian.SpectralObject AddCommGrpCat.{w} EInt :=
  singleFunctor _ 0 ⋙ pf.rightDerivedFunctor ⋙ TStructure.t.spectralObjectFunctor ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor (derivedGlobalSections (J := J)) EInt

/-- The Leray spectral object of a sheaf for an additive direct image. -/
noncomputable abbrev leraySpectralObject (F : Sheaf K AddCommGrpCat.{v}) :
    Abelian.SpectralObject AddCommGrpCat.{w} EInt :=
  (leraySpectralObjectFunctor pf).obj F

instance (F : Sheaf K AddCommGrpCat.{v}) : (leraySpectralObject pf F).IsFirstQuadrant := by
  let X := pf.rightDerivedFunctor.obj ((singleFunctor _ 0).obj F)
  let Z := (singleFunctor _ 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  have : TStructure.t.IsGE X 0 := pf.rightDerivedFunctor_obj_single_isGE_zero F
  have : TStructure.t.IsLE Z 0 := inferInstanceAs (Z.IsLE 0)
  exact TStructure.t.isFirstQuadrant_mapHomologicalFunctor_spectralObject _
    (fun Y hY ↦ TStructure.t.isZero_preadditiveCoyoneda_obj_of_isLE_of_isGE
      Z Y zero_lt_one) X

/-- The underlying abutment is the derived global sections of the total derived direct image
in degree `n`. -/
noncomputable def leraySpectralObjectAbutmentIso (F : Sheaf K AddCommGrpCat.{v}) (n : ℤ) :
    (leraySpectralObject pf F).abutment n ≅
      ((derivedGlobalSections (J := J)).shift n).obj
        (pf.rightDerivedFunctor.obj ((singleFunctor _ 0).obj F)) :=
  TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso _ _ _

/-- The cohomological spectral sequence of the Leray spectral object. Its terms are supported
in the first quadrant. -/
noncomputable abbrev leraySpectralSequence (F : Sheaf K AddCommGrpCat.{v}) :=
  (leraySpectralObject pf F).spectralSequence coreE₂Cohomological

/-- The Leray spectral sequence strongly converges in every total degree to the finite
filtration of the abutment defined by the truncations of the total derived direct image. -/
noncomputable def leraySpectralSequenceStrongConvergence (F : Sheaf K AddCommGrpCat.{v}) :
    (leraySpectralSequence pf F).StrongConvergence (TauCeti.BidegreeAssignment.cohomological 2)
      Set.univ (leraySpectralObject pf F).filteredAbutment :=
  (leraySpectralObject pf F).strongConvergenceOfHasConvergenceBounds Set.univ
    (fun n _ ↦ ⟨min 0 (n + 1), n + 1,
      (leraySpectralObject pf F).hasConvergenceBounds_of_isFirstQuadrant n⟩)

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- On degree-zero objects, shifted derived global sections are ordinary sheaf cohomology. -/
noncomputable def derivedGlobalSectionsSingleIso (p : ℕ) :
    singleFunctor (Sheaf J AddCommGrpCat.{v}) 0 ⋙
        (derivedGlobalSections (J := J)).shift (p : ℤ) ≅
      Abelian.extFunctorObj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))) p := by
  let e : (derivedGlobalSections (J := J)).shift (p : ℤ) ≅
      shiftFunctor _ (p : ℤ) ⋙ derivedGlobalSections (J := J) :=
    (derivedGlobalSections (J := J)).isoShift (p : ℤ)
  refine isoWhiskerLeft _ e ≪≫ ?_
  apply Iso.symm
  refine NatIso.ofComponents (fun _ ↦ Abelian.Ext.homAddEquiv.toAddCommGrpIso) ?_
  intro S T f
  ext x
  exact Abelian.Ext.comp_hom x (Abelian.Ext.mk₀ f) (add_zero p) |>.trans <| by
    rw [Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀]
    rfl

/-- The degree `p, q` term on page `2` of the Leray sequence is the `p`th sheaf cohomology
of the `q`th right derived direct image. -/
noncomputable def leraySpectralSequenceE₂Iso (F : Sheaf K AddCommGrpCat.{v}) (p q : ℕ) :
    ((leraySpectralSequence pf F).page 2).X (p, q) ≅
      AddCommGrpCat.of (Sheaf.H ((pf.rightDerived q).obj F) p) :=
  spectralSequenceFirstPageXIso (derivedGlobalSections (J := J)) _ p q ≪≫
    ((derivedGlobalSections (J := J)).shift (p : ℤ)).mapIso
      ((singleFunctor _ 0).mapIso ((pf.rightDerivedFunctorHomologyIso q).app F)) ≪≫
    (derivedGlobalSectionsSingleIso (J := J) p).app _

/-- The page-two identification commutes with morphisms of coefficient sheaves. -/
@[reassoc]
lemma leraySpectralSequenceE₂Iso_hom_naturality {F G : Sheaf K AddCommGrpCat.{v}}
    (f : F ⟶ G) (p q : ℕ) :
    spectralSequencePageXMap coreE₂Cohomological ((leraySpectralObjectFunctor pf).map f)
        2 le_rfl (p, q) ≫ (leraySpectralSequenceE₂Iso pf G p q).hom =
      (leraySpectralSequenceE₂Iso pf F p q).hom ≫
        AddCommGrpCat.ofHom (Sheaf.H.map ((pf.rightDerived q).map f) p) := by
  let H := derivedGlobalSections (J := J)
  let g := pf.rightDerivedFunctor.map ((singleFunctor _ 0).map f)
  have hpage := spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom H g (p : ℤ) (q : ℤ)
  have hcoh := ((pf.rightDerivedFunctorHomologyIso q).hom.naturality f)
  have hsections :=
    (derivedGlobalSectionsSingleIso (J := J) p).hom.naturality ((pf.rightDerived q).map f)
  simp only [Functor.comp_map] at hcoh hsections
  simp only [leraySpectralSequenceE₂Iso, leraySpectralObjectFunctor, Functor.comp_map,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% hpage]
  dsimp only [g] at ⊢
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, hcoh,
    Functor.map_comp, Functor.map_comp, Category.assoc, hsections]
  rfl

section Abutment

variable {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}}
  [pb.Additive] [Limits.PreservesFiniteLimits pb] [Limits.PreservesFiniteColimits pb]
  [HasExt.{w} (Sheaf K AddCommGrpCat.{v})]
  (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

/-- Derived global sections commute with total derived pushforward when the exact pullback
carries the constant integral sheaf to the constant integral sheaf. -/
noncomputable def derivedPushforwardCompGlobalSectionsIso (n : ℤ) :
    pf.rightDerivedFunctor ⋙ ((derivedGlobalSections (J := J)).shift n) ≅
      (derivedGlobalSections (J := K)).shift n := by
  let Z := (singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let Z' := (singleFunctor (Sheaf K AddCommGrpCat.{v}) 0).obj
    ((constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let e : Z' ≅ pb.mapDerivedCategory.obj Z :=
    (singleFunctor _ 0).mapIso c ≪≫ (pb.mapDerivedCategorySingleFunctor 0).symm.app _
  let a := adj.mapDerivedCategoryAdjunction
  let η : pf.rightDerivedFunctor ⋙ (derivedGlobalSections (J := J)) ≅
      preadditiveCoyoneda.obj (Opposite.op (pb.mapDerivedCategory.obj Z)) :=
    NatIso.ofComponents (fun X ↦ (a.homAddEquiv Z X).symm.toAddCommGrpIso) (fun f ↦ by
      ext x
      exact a.homEquiv_naturality_right_symm x f)
  let ζ : pf.rightDerivedFunctor ⋙ (derivedGlobalSections (J := J)) ≅
      derivedGlobalSections (J := K) :=
    η ≪≫ preadditiveCoyoneda.mapIso e.op
  exact isoWhiskerLeft _ ((derivedGlobalSections (J := J)).isoShift n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (pf.rightDerivedFunctor.commShiftIso n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ ζ ≪≫
    ((derivedGlobalSections (J := K)).isoShift n).symm

/-- The Leray spectral object abuts to ordinary cohomology of the coefficient sheaf on the
source site. -/
noncomputable def leraySpectralObjectCohomologyAbutmentIso (F : Sheaf K AddCommGrpCat.{v})
    (n : ℕ) : (leraySpectralObject pf F).abutment n ≅ AddCommGrpCat.of (Sheaf.H F n) :=
  leraySpectralObjectAbutmentIso pf F n ≪≫
    (derivedPushforwardCompGlobalSectionsIso pf adj c n).app ((singleFunctor _ 0).obj F) ≪≫
    (derivedGlobalSectionsSingleIso (J := K) n).app F

omit [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] in
/-- The identification of the abutment with sheaf cohomology is natural in the coefficient. -/
@[reassoc]
lemma leraySpectralObjectCohomologyAbutmentIso_hom_naturality
    {F G : Sheaf K AddCommGrpCat.{v}} (f : F ⟶ G) (n : ℕ) :
    (((leraySpectralObjectFunctor pf).map f).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (leraySpectralObjectCohomologyAbutmentIso pf adj c G n).hom =
    (leraySpectralObjectCohomologyAbutmentIso pf adj c F n).hom ≫
      AddCommGrpCat.ofHom (Sheaf.H.map f n) := by
  have h₁ := TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso_hom_naturality
    (derivedGlobalSections (J := J))
    (pf.rightDerivedFunctor.map ((singleFunctor _ 0).map f)) (n : ℤ)
  have h₂ := (derivedPushforwardCompGlobalSectionsIso pf adj c (n : ℤ)).hom.naturality
    ((singleFunctor _ 0).map f)
  have h₃ := (derivedGlobalSectionsSingleIso (J := K) n).hom.naturality f
  simp only [Functor.comp_map] at h₂ h₃
  simp only [leraySpectralObjectCohomologyAbutmentIso, leraySpectralObjectAbutmentIso,
    leraySpectralObjectFunctor, Functor.comp_map,
    Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  rfl

end Abutment

end CategoryTheory.Sheaf
