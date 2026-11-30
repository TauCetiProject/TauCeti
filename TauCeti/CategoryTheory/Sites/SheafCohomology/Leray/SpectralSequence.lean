/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.SpectralObject
public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology

/-!
# The spectral object for Leray cohomology

Apply hypercohomology to the truncations of `Rf_* F[0]`, the total derived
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

variable (pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v}) [pf.Additive]

/-- The Leray spectral object is functorial in the coefficient sheaf. -/
noncomputable abbrev leraySpectralObjectFunctor :
    Sheaf K AddCommGrpCat.{v} ⥤ Abelian.SpectralObject AddCommGrpCat.{w} EInt :=
  singleFunctor _ 0 ⋙ pf.rightDerivedFunctor ⋙ TStructure.t.spectralObjectFunctor ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor (hypercohomology (J := J)) EInt

/-- The Leray spectral object of a sheaf for an additive direct image. -/
noncomputable abbrev leraySpectralObject (F : Sheaf K AddCommGrpCat.{v}) :
    Abelian.SpectralObject AddCommGrpCat.{w} EInt :=
  (leraySpectralObjectFunctor pf).obj F

/-- The total derived direct image of a sheaf lies in `D^{≥0}` and the constant integral sheaf
is placed in degree zero, so the Leray spectral object has first-quadrant support. -/
instance (F : Sheaf K AddCommGrpCat.{v}) : (leraySpectralObject pf F).IsFirstQuadrant := by
  let X := pf.rightDerivedFunctor.obj ((singleFunctor _ 0).obj F)
  let Z := (singleFunctor _ 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  have : TStructure.t.IsGE X 0 := pf.isGE_rightDerivedFunctor_obj_singleFunctor_obj F
  have : TStructure.t.IsLE Z 0 := inferInstanceAs (Z.IsLE 0)
  exact inferInstanceAs ((TStructure.t.spectralObject X).mapHomologicalFunctor
    (preadditiveCoyoneda.obj (Opposite.op Z))).IsFirstQuadrant

/-- The underlying abutment is the degree-`n` hypercohomology of the total derived direct
image. -/
noncomputable def leraySpectralObjectAbutmentIso (F : Sheaf K AddCommGrpCat.{v}) (n : ℤ) :
    (leraySpectralObject pf F).abutment n ≅
      ((hypercohomology (J := J)).shift n).obj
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

/-- The degree `p, q` term on page `2` of the Leray sequence is the `p`th sheaf cohomology
of the `q`th right derived direct image. -/
noncomputable def leraySpectralSequenceE₂Iso (F : Sheaf K AddCommGrpCat.{v}) (p q : ℕ) :
    ((leraySpectralSequence pf F).page 2).X (p, q) ≅
      AddCommGrpCat.of (Sheaf.H ((pf.rightDerived q).obj F) p) :=
  spectralSequenceFirstPageXIso (hypercohomology (J := J)) _ p q ≪≫
    ((hypercohomology (J := J)).shift (p : ℤ)).mapIso
      ((singleFunctor _ 0).mapIso ((pf.rightDerivedFunctorHomologyIso q).app F)) ≪≫
    (singleFunctorCompHypercohomologyShiftIso (J := J) p).app _

/-- The page-two identification commutes with morphisms of coefficient sheaves. -/
@[reassoc]
lemma leraySpectralSequenceE₂Iso_hom_naturality {F G : Sheaf K AddCommGrpCat.{v}}
    (f : F ⟶ G) (p q : ℕ) :
    spectralSequencePageXMap coreE₂Cohomological ((leraySpectralObjectFunctor pf).map f)
        2 le_rfl (p, q) ≫ (leraySpectralSequenceE₂Iso pf G p q).hom =
      (leraySpectralSequenceE₂Iso pf F p q).hom ≫
        AddCommGrpCat.ofHom (Sheaf.H.map ((pf.rightDerived q).map f) p) := by
  let H := hypercohomology (J := J)
  let g := pf.rightDerivedFunctor.map ((singleFunctor _ 0).map f)
  have hpage := spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom H g (p : ℤ) (q : ℤ)
  have hcoh := congrArg ((H.shift (p : ℤ)).map)
    (congrArg (singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).map
      ((pf.rightDerivedFunctorHomologyIso q).hom.naturality f))
  have hsections :=
    (singleFunctorCompHypercohomologyShiftIso (J := J) p).hom.naturality ((pf.rightDerived q).map f)
  simp only [Functor.comp_map, Functor.map_comp] at hcoh hsections
  simp only [leraySpectralSequenceE₂Iso, leraySpectralObjectFunctor, Functor.comp_map,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  have hmap : (Abelian.extFunctorObj _ p).map ((pf.rightDerived q).map f) =
      AddCommGrpCat.ofHom (Sheaf.H.map ((pf.rightDerived q).map f) p) := by
    ext x
    exact (Sheaf.H.map_apply _ x).symm
  rw [reassoc_of% hpage, reassoc_of% hcoh, hsections, hmap]


section Abutment

variable {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}}
  [pb.Additive] [Limits.PreservesFiniteLimits pb] [Limits.PreservesFiniteColimits pb]
  [HasExt.{w} (Sheaf K AddCommGrpCat.{v})]
  (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

omit [pf.Additive] in
/-- The Leray spectral object abuts to ordinary cohomology of the coefficient sheaf on the
source site. -/
noncomputable def leraySpectralObjectCohomologyAbutmentIso (F : Sheaf K AddCommGrpCat.{v})
    (n : ℕ) :
    letI := adj.right_adjoint_additive
    (leraySpectralObject pf F).abutment n ≅ AddCommGrpCat.of (Sheaf.H F n) :=
  letI := adj.right_adjoint_additive
  leraySpectralObjectAbutmentIso pf F n ≪≫
    (rightDerivedFunctorCompHypercohomologyShiftIso pf adj c n).app ((singleFunctor _ 0).obj F) ≪≫
    (singleFunctorCompHypercohomologyShiftIso (J := K) n).app F

omit [pf.Additive] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] in
/-- The identification of the abutment with sheaf cohomology is natural in the coefficient. -/
@[reassoc]
lemma leraySpectralObjectCohomologyAbutmentIso_hom_naturality
    {F G : Sheaf K AddCommGrpCat.{v}} (f : F ⟶ G) (n : ℕ) :
    letI := adj.right_adjoint_additive
    (((leraySpectralObjectFunctor pf).map f).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (leraySpectralObjectCohomologyAbutmentIso pf adj c G n).hom =
    (leraySpectralObjectCohomologyAbutmentIso pf adj c F n).hom ≫
      AddCommGrpCat.ofHom (Sheaf.H.map f n) := by
  let := adj.right_adjoint_additive
  have h₁ := TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso_hom_naturality
    (hypercohomology (J := J))
    (pf.rightDerivedFunctor.map ((singleFunctor _ 0).map f)) (n : ℤ)
  have h₂ := (rightDerivedFunctorCompHypercohomologyShiftIso pf adj c (n : ℤ)).hom.naturality
    ((singleFunctor _ 0).map f)
  have h₃ := (singleFunctorCompHypercohomologyShiftIso (J := K) n).hom.naturality f
  simp only [Functor.comp_map] at h₂ h₃
  simp only [leraySpectralObjectCohomologyAbutmentIso, leraySpectralObjectAbutmentIso,
    leraySpectralObjectFunctor, Functor.comp_map,
    Iso.trans_hom, Iso.app_hom, Category.assoc]
  have hmap : (Abelian.extFunctorObj _ n).map f = AddCommGrpCat.ofHom (Sheaf.H.map f n) := by
    ext x
    exact (Sheaf.H.map_apply _ x).symm
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, hmap]

end Abutment

end CategoryTheory.Sheaf
