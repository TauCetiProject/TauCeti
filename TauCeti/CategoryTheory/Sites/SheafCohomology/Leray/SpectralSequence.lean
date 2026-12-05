/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.SpectralSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge

/-!
# The spectral object for Leray cohomology

Apply hypercohomology to the truncations of `Rf_* F[0]`, the total derived
pushforward of a sheaf in degree zero. The resulting first-quadrant spectral object
has page `E₂^{p,q} = Hᵖ(C, Rᵠf_* F)`, and its spectral sequence strongly converges to the
filtration of the abutment defined by the truncations of `Rf_* F[0]`. When `f_*` has an exact
left adjoint `f⁻¹` and an isomorphism `ℤ ≅ f⁻¹ ℤ` of constant integral sheaves is given, the
underlying abutment in degree `n` is naturally identified with `Hⁿ(F)` on the source site.

The spectral object, its strong convergence, the page-two terms and the abutment are the instance
`H = hypercohomology` of `CategoryTheory.Functor.rightDerivedSpectralObject`.

Under the identifications of the abutment, the edge map `Sheaf.H.lerayEdge`, defined as pullback
to `Hⁿ(D, f⁻¹ f_* F)` followed by the counit `f⁻¹ f_* F ⟶ F`, is the map induced on
hypercohomology by the comparison `f_* F[0] ⟶ Rf_* F[0]` of the sheaf `f_* F` with the total
derived direct image (`CategoryTheory.Sheaf.H.lerayEdge_eq_unit_comp`), which is how Stacks,
Lemma 21.14.5 (0732), describes the edge map of the Leray spectral sequence. Applied to `f⁻¹ G`
after the unit `G ⟶ f_* f⁻¹ G`, it describes the pullback of cohomology `Sheaf.H.pullback` as the
composite `Hⁿ(C, G) ⟶ Hⁿ(C, f_* f⁻¹ G) ⟶ Hⁿ(C, Rf_* f⁻¹ G) = Hⁿ(D, f⁻¹ G)`
(`CategoryTheory.Sheaf.H.pullback_eq_unit_comp`, Stacks, Remark 21.14.4 (08J6)). Identifying
this map with the edge morphism of the spectral sequence is not done here.

## References

* [Stacks Project, Lemma 21.14.5 (Tag 0732)](https://stacks.math.columbia.edu/tag/0732).
* [Stacks Project, Remark 21.14.4 (Tag 08J6)](https://stacks.math.columbia.edu/tag/08J6).
-/

public section

open CategoryTheory Functor DerivedCategory Triangulated Abelian.SpectralObject

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory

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
  pf.rightDerivedSpectralObjectFunctor (hypercohomology (J := J))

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

/-- The cohomological spectral sequence of the Leray spectral object. Its terms are supported
in the first quadrant. -/
noncomputable abbrev leraySpectralSequence (F : Sheaf K AddCommGrpCat.{v}) :=
  (leraySpectralObject pf F).spectralSequence coreE₂Cohomological

/-- The Leray spectral sequence strongly converges in every total degree to the finite
filtration of the abutment defined by the truncations of the total derived direct image. -/
noncomputable def leraySpectralSequenceStrongConvergence (F : Sheaf K AddCommGrpCat.{v}) :
    (leraySpectralSequence pf F).StrongConvergence (TauCeti.BidegreeAssignment.cohomological 2)
      Set.univ (leraySpectralObject pf F).filteredAbutment :=
  pf.rightDerivedSpectralSequenceStrongConvergence _ F

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- The degree `p, q` term on page `2` of the Leray sequence is the `p`th sheaf cohomology
of the `q`th right derived direct image. -/
noncomputable def leraySpectralSequenceSecondPageXIso (F : Sheaf K AddCommGrpCat.{v})
    (p q : ℕ) :
    ((leraySpectralSequence pf F).page 2).X (p, q) ≅
      (Sheaf.functorH J p).obj ((pf.rightDerived q).obj F) :=
  pf.rightDerivedSpectralSequenceSecondPageXIso F p q (singleFunctorCompHypercohomologyShiftIso p)

/-- The page-two identification is the page-two term of the truncation spectral object,
followed by the identification of the cohomology of `Rf_* F[0]` with the classical right
derived functor and the comparison of hypercohomology with sheaf cohomology. -/
lemma leraySpectralSequenceSecondPageXIso_hom (F : Sheaf K AddCommGrpCat.{v}) (p q : ℕ) :
    (leraySpectralSequenceSecondPageXIso pf F p q).hom =
      (spectralSequenceFirstPageXIso (hypercohomology (J := J))
          (pf.rightDerivedFunctor.obj ((singleFunctor _ 0).obj F)) p q).hom ≫
        ((hypercohomology (J := J)).shift (p : ℤ)).map
          ((singleFunctor _ 0).map ((pf.rightDerivedFunctorHomologyIso q).hom.app F)) ≫
        (singleFunctorCompHypercohomologyShiftIso (J := J) p).hom.app _ :=
  pf.rightDerivedSpectralSequenceSecondPageXIso_hom F p q _

/-- The page-two identification commutes with morphisms of coefficient sheaves. -/
@[reassoc]
lemma leraySpectralSequenceSecondPageXIso_hom_naturality {F G : Sheaf K AddCommGrpCat.{v}}
    (f : F ⟶ G) (p q : ℕ) :
    spectralSequencePageXMap coreE₂Cohomological ((leraySpectralObjectFunctor pf).map f)
        2 le_rfl (p, q) ≫ (leraySpectralSequenceSecondPageXIso pf G p q).hom =
      (leraySpectralSequenceSecondPageXIso pf F p q).hom ≫
        (Sheaf.functorH J p).map ((pf.rightDerived q).map f) :=
  pf.rightDerivedSpectralSequenceSecondPageXIso_hom_naturality f p q
    (singleFunctorCompHypercohomologyShiftIso p)

section Abutment

variable {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}}
  [Limits.PreservesFiniteLimits pb]
  [HasExt.{w} (Sheaf K AddCommGrpCat.{v})]
  (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

omit [pf.Additive] in
/-- The Leray spectral object abuts to ordinary cohomology of the coefficient sheaf on the
source site. -/
noncomputable def leraySpectralObjectCohomologyAbutmentIso (F : Sheaf K AddCommGrpCat.{v})
    (n : ℕ) :
    letI := adj.isLeftAdjoint
    letI := pb.additive_of_preserves_binary_products
    letI := adj.right_adjoint_additive
    (leraySpectralObject pf F).abutment n ≅ (Sheaf.functorH K n).obj F :=
  letI := adj.isLeftAdjoint
  letI := pb.additive_of_preserves_binary_products
  letI := adj.right_adjoint_additive
  pf.rightDerivedSpectralObjectAbutmentIso F n
    (isoWhiskerLeft (singleFunctor _ 0)
        (pf.rightDerivedFunctorCompHypercohomologyShiftIso adj c n) ≪≫
      singleFunctorCompHypercohomologyShiftIso (J := K) n)

omit [pf.Additive] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] in
/-- The identification of the abutment with sheaf cohomology is the truncation comparison of
the abutment, followed by the commutation of hypercohomology with the derived pushforward and
the comparison of hypercohomology with sheaf cohomology. -/
lemma leraySpectralObjectCohomologyAbutmentIso_hom (F : Sheaf K AddCommGrpCat.{v}) (n : ℕ) :
    letI := adj.isLeftAdjoint
    letI := pb.additive_of_preserves_binary_products
    letI := adj.right_adjoint_additive
    (leraySpectralObjectCohomologyAbutmentIso pf adj c F n).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
          (hypercohomology (J := J)) (pf.rightDerivedFunctor.obj ((singleFunctor _ 0).obj F))
          n).hom ≫
        (pf.rightDerivedFunctorCompHypercohomologyShiftIso adj c n).hom.app
          ((singleFunctor _ 0).obj F) ≫
        (singleFunctorCompHypercohomologyShiftIso (J := K) n).hom.app F :=
  letI := adj.isLeftAdjoint
  letI := pb.additive_of_preserves_binary_products
  letI := adj.right_adjoint_additive
  pf.rightDerivedSpectralObjectAbutmentIso_hom F n _

omit [pf.Additive] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] in
/-- The identification of the abutment with sheaf cohomology is natural in the coefficient. -/
@[reassoc]
lemma leraySpectralObjectCohomologyAbutmentIso_hom_naturality
    {F G : Sheaf K AddCommGrpCat.{v}} (f : F ⟶ G) (n : ℕ) :
    letI := adj.isLeftAdjoint
    letI := pb.additive_of_preserves_binary_products
    letI := adj.right_adjoint_additive
    (((leraySpectralObjectFunctor pf).map f).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (leraySpectralObjectCohomologyAbutmentIso pf adj c G n).hom =
    (leraySpectralObjectCohomologyAbutmentIso pf adj c F n).hom ≫
      (Sheaf.functorH K n).map f :=
  letI := adj.isLeftAdjoint
  letI := pb.additive_of_preserves_binary_products
  letI := adj.right_adjoint_additive
  pf.rightDerivedSpectralObjectAbutmentIso_hom_naturality f n _

end Abutment

end CategoryTheory.Functor

namespace CategoryTheory.Sheaf.H

open TauCeti.CategoryTheory Abelian

universe v w

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] [HasExt.{w} (Sheaf K AddCommGrpCat.{v})]
  {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}} [pb.Additive]
  [Limits.PreservesFiniteLimits pb] [Limits.PreservesFiniteColimits pb]
  {pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v}} [pf.Additive] (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

/-- The edge map `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` of the Leray spectral sequence is the map induced on
hypercohomology by the comparison `f_* F[0] ⟶ Rf_* F[0]`, followed by the identification
`Hⁿ(C, Rf_* F[0]) ≅ Hⁿ(D, F)` of the abutment, which transposes along the derived adjunction
`f⁻¹ ⊣ Rf_*`. -/
theorem lerayEdge_eq_unit_comp (F : Sheaf K AddCommGrpCat.{v}) (n : ℕ) (x : H (pf.obj F) n) :
    lerayEdge adj c.hom F n x =
      (singleFunctorCompHypercohomologyShiftIso (J := K) n).hom.app F
        ((pf.rightDerivedFunctorCompHypercohomologyShiftIso adj c n).hom.app
          ((singleFunctor _ 0).obj F)
          (((hypercohomology (J := J)).shift (n : ℤ)).map
            ((pf.rightDerivedFunctorSingleUnit 0).app F)
            ((singleFunctorCompHypercohomologyShiftIso (J := J) n).inv.app (pf.obj F) x))) := by
  -- Postcomposition in hypercohomology, read through the shift identifications.
  have key : ∀ {A B : DerivedCategory (Sheaf J AddCommGrpCat.{v})} (g : A ⟶ B)
      (y : (singleFunctor _ 0).obj ((constantSheaf J AddCommGrpCat.{v}).obj
        (AddCommGrpCat.of (ULift ℤ))) ⟶ A⟦(n : ℤ)⟧),
      ((hypercohomology (J := J)).isoShift (n : ℤ)).inv.app B
        (((hypercohomology (J := J)).shift (n : ℤ)).map g
          (((hypercohomology (J := J)).isoShift (n : ℤ)).hom.app A y)) = y ≫ g⟦(n : ℤ)⟧' := by
    intro A B g y
    have h := ConcreteCategory.congr_hom
      ((hypercohomology (J := J)).isoShift_hom_naturality (n : ℤ) g) y
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    erw [← h, Iso.hom_inv_id_app_apply]
    rfl
  rw [singleFunctorCompHypercohomologyShiftIso_inv_app_apply,
    rightDerivedFunctorCompHypercohomologyShiftIso_hom_app_apply,
    singleFunctorCompHypercohomologyShiftIso_hom_app_apply]
  erw [key, Iso.hom_inv_id_app_apply]
  rw [AddEquiv.eq_symm_apply, Ext.homAddEquiv_apply, lerayEdge_apply, pullback_apply, H.map_apply,
    Ext.comp_hom, Ext.comp_hom, Ext.mk₀_hom, Ext.mk₀_hom, Ext.mapExactFunctor_hom,
    Adjunction.homEquiv_counit, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.map]
  -- The derived counit commutes with the shift and transposes `f_* F[0] ⟶ Rf_* F[0]` to the
  -- counit `f⁻¹ f_* F ⟶ F` placed in degree zero.
  have hε := adj.mapDerivedCategoryAdjunction.commShiftIso_inv_app_counit_app ℤ (n : ℤ)
    ((singleFunctor _ 0).obj F)
  rw [Functor.commShiftIso_comp_inv_app, Category.assoc,
    ← cancel_epi ((pb.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app _),
    Iso.hom_inv_id_app_assoc] at hε
  have hu := (pb.mapDerivedCategory.commShiftIso (n : ℤ)).hom.naturality
    ((pf.rightDerivedFunctorSingleUnit 0).app F)
  have hc := adj.mapDerivedCategory_map_rightDerivedFunctorSingleUnit_app_comp_counit_app 0 F
  simp only [Functor.comp_map] at hu
  simp only [Category.assoc]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hε, reassoc_of% hu,
    ← (shiftFunctor _ (n : ℤ)).map_comp (pb.mapDerivedCategory.map _), hc, Functor.map_comp]

/-- The pullback `Hⁿ(C, G) ⟶ Hⁿ(D, f⁻¹ G)` of cohomology is the map induced by the unit
`G ⟶ f_* f⁻¹ G`, followed by the map induced on hypercohomology by the comparison
`f_* f⁻¹ G[0] ⟶ Rf_* f⁻¹ G[0]` and the identification `Hⁿ(C, Rf_* f⁻¹ G[0]) ≅ Hⁿ(D, f⁻¹ G)`. -/
theorem pullback_eq_unit_comp (G : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (x : H G n) :
    pullback pb c.hom G n x =
      (singleFunctorCompHypercohomologyShiftIso (J := K) n).hom.app (pb.obj G)
        ((pf.rightDerivedFunctorCompHypercohomologyShiftIso adj c n).hom.app
          ((singleFunctor _ 0).obj (pb.obj G))
          (((hypercohomology (J := J)).shift (n : ℤ)).map
            ((pf.rightDerivedFunctorSingleUnit 0).app (pb.obj G))
            ((singleFunctorCompHypercohomologyShiftIso (J := J) n).inv.app (pf.obj (pb.obj G))
              (H.map (adj.unit.app G) n x)))) := by
  rw [← lerayEdge_eq_unit_comp, lerayEdge_apply, pullback_naturality, ← H.map_comp_apply]
  simp

end CategoryTheory.Sheaf.H
