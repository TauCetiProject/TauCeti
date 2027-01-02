/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivabilityStructure
import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import TauCeti.Algebra.Homology.DerivedCategory.Localization
import TauCeti.CategoryTheory.Functor.Derived.LeftDerived.Precomp
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Left derived functors computed by K-flat complexes

Let `C` be a monoidal abelian category in which K-flat complexes form a left derivability
structure, and let `F : C ⥤ D` be an additive functor to an abelian category that sends
quasi-isomorphisms between K-flat complexes to quasi-isomorphisms. Then (the first item only needs
`D` to have zero morphisms and homology, and `F` to preserve zero morphisms):

* the K-flat localizer morphism derives termwise `F` followed by any functor inverting
  quasi-isomorphisms (`CategoryTheory.Functor.derives_mapHomologicalComplex_comp_of_isKFlat`);
* `F` on homotopy categories, followed by `DerivedCategory.Qh`, has a left derived functor
  `D(C) ⥤ D(D)` with respect to quasi-isomorphisms
  (`CategoryTheory.Functor.hasLeftDerivedFunctor_mapHomotopyCategory_comp_Qh_of_isKFlat`);
* a functor `LF : D(C) ⥤ D(D)` with a natural transformation `Qh ⋙ LF ⟶ F ⋙ Qh` is such a left
  derived functor as soon as every K-flat complex receives a quasi-isomorphism from a K-flat
  complex on which the transformation is invertible
  (`CategoryTheory.Functor.isLeftDerivedFunctor_of_isIso_app_quotient_obj_of_isKFlat`);
* every such left derived functor is absolute, i.e. stays a left derived functor after
  postcomposition with an arbitrary functor
  (`CategoryTheory.Functor.isLeftDerivedFunctor_comp_of_isKFlat`), and its comparison map is an
  isomorphism on K-flat complexes
  (`CategoryTheory.Functor.isIso_app_quotient_obj_of_isKFlat`), so that `LF` is `F` applied
  termwise on K-flat complexes (`CategoryTheory.Functor.leftDerivedKFlatIso`), naturally in maps of
  K-flat complexes (`CategoryTheory.Functor.leftDerivedKFlatIso_hom_naturality`). On an arbitrary
  cochain complex `K` the comparison is a natural map `LF K ⟶ F K`
  (`CategoryTheory.Functor.leftDerivedComparison`).

The derived functor is taken on the homotopy category, so that it can be compared with right
derived functors defined there; the passage between cochain complexes and the homotopy category
uses `CategoryTheory.Functor.isLeftDerivedFunctor_iff_precomp_of_isLocalization` and
`CategoryTheory.Functor.isLeftDerivedFunctor_precomp_quotient`.
-/

public section

open CategoryTheory DerivedCategory

universe w w'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HomologicalComplex.HasTensor K L] [Category* D]

section Derives

variable [Limits.HasZeroMorphisms D] [CategoryWithHomology D] (F : C ⥤ D)
  [F.PreservesZeroMorphisms]
  (hF : ∀ {P P' : CochainComplex C ℤ} [P.IsKFlat] [P'.IsKFlat] (g : P ⟶ P') [QuasiIso g],
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map g))
  {H : Type*} [Category* H] (G : CochainComplex D ℤ ⥤ H)
  (hG : (HomologicalComplex.quasiIso D (.up ℤ)).IsInvertedBy G)

include hF hG in
/-- If `F` sends quasi-isomorphisms between K-flat complexes to quasi-isomorphisms, the K-flat
localizer morphism derives termwise `F` followed by any functor `G` inverting
quasi-isomorphisms. -/
theorem derives_mapHomologicalComplex_comp_of_isKFlat :
    (CochainComplex.KFlat.localizerMorphism C).Derives (F.mapHomologicalComplex (.up ℤ) ⋙ G) := by
  rw [LocalizerMorphism.Derives, CochainComplex.KFlat.localizerMorphism_functor]
  intro P P' g hg
  have : QuasiIso g.hom := (CochainComplex.KFlat.quasiIso_iff g).1 hg
  exact hG _ ((HomologicalComplex.mem_quasiIso_iff _).2 (hF g.hom))

end Derives

variable [Abelian D] (F : C ⥤ D) [F.Additive]
  (hF : ∀ {P P' : CochainComplex C ℤ} [P.IsKFlat] [P'.IsKFlat] (g : P ⟶ P') [QuasiIso g],
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map g))
  [HasDerivedCategory.{w'} D]

include hF in
/-- The K-flat localizer morphism derives the quotient functor to the homotopy category followed
by `F` on homotopy categories and `DerivedCategory.Qh`. -/
private lemma derives_quotient_comp_mapHomotopyCategory_comp_Qh :
    (CochainComplex.KFlat.localizerMorphism C).Derives
      (HomotopyCategory.quotient C (.up ℤ) ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso _ (isoWhiskerLeft _
    ((associator _ _ _).symm ≪≫ isoWhiskerRight (F.mapHomotopyCategoryFactors _).symm Qh ≪≫
      associator _ _ _))).1
    (F.derives_mapHomologicalComplex_comp_of_isKFlat hF (HomotopyCategory.quotient _ _ ⋙ Qh)
      (Localization.inverts _ _))

variable [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]

include hF in
/-- If `F` sends quasi-isomorphisms between K-flat complexes to quasi-isomorphisms, then `F` on
homotopy categories, followed by `DerivedCategory.Qh`, has a left derived functor with respect to
quasi-isomorphisms. -/
theorem hasLeftDerivedFunctor_mapHomotopyCategory_comp_Qh_of_isKFlat :
    (F.mapHomotopyCategory (.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso C (.up ℤ)) := by
  -- Existence does not depend on the model of `D(C)`; compare with the standard one.
  let := HasDerivedCategory.standard C
  rw [hasLeftDerivedFunctor_iff_precomp_of_isLocalization (HomotopyCategory.quotient _ _)
    (HomologicalComplex.homotopyEquivalences _ _) Qh _ _ (HomologicalComplex.quasiIso _ _)]
  have := (derives_quotient_comp_mapHomotopyCategory_comp_Qh F hF).hasPointwiseLeftDerivedFunctor
  infer_instance

include hF in
/-- **Recognizing a K-flat left derived functor.** If `F` sends quasi-isomorphisms between K-flat
complexes to quasi-isomorphisms, then a functor `LF : D(C) ⥤ D(D)` with a natural transformation
`α : Qh ⋙ LF ⟶ F ⋙ Qh` (with `F` applied on homotopy categories) is a left derived functor of `F`
as soon as every K-flat complex `P` receives a quasi-isomorphism `R ⟶ P` from a K-flat complex `R`
on which `α` is invertible. Both `LF` and `F` invert such a quasi-isomorphism, so `α` is then
invertible on every K-flat complex. -/
theorem isLeftDerivedFunctor_of_isIso_app_quotient_obj_of_isKFlat [HasDerivedCategory.{w} C]
    {LF : DerivedCategory C ⥤ DerivedCategory D}
    (α : Qh ⋙ LF ⟶ F.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (hα : ∀ (P : CochainComplex C ℤ) [P.IsKFlat], ∃ (R : CochainComplex C ℤ) (π : R ⟶ P)
      (_ : QuasiIso π) (_ : R.IsKFlat), IsIso (α.app ((HomotopyCategory.quotient _ _).obj R))) :
    LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ)) := by
  rw [isLeftDerivedFunctor_iff_precomp_of_isLocalization (HomotopyCategory.quotient _ _)
    (HomologicalComplex.homotopyEquivalences _ _) _ (HomologicalComplex.quasiIso _ _)]
  refine (derives_quotient_comp_mapHomotopyCategory_comp_Qh F hF).isLeftDerivedFunctor_of_isIso _
    fun P ↦ ?_
  have hP : IsIso (α.app ((HomotopyCategory.quotient _ _).obj P.obj)) := by
    obtain ⟨R, π, hπ, _, _⟩ := hα P.obj
    have : IsIso ((Qh ⋙ LF).map ((HomotopyCategory.quotient _ _).map π)) := by
      have := (TauCeti.isIso_Qh_map_quotient_map_iff_quasiIso π).2 hπ
      dsimp
      infer_instance
    have : IsIso ((F.mapHomotopyCategory (.up ℤ) ⋙ Qh).map
        ((HomotopyCategory.quotient _ _).map π)) := by
      rw [comp_map, mapHomotopyCategory_map]
      exact (TauCeti.isIso_Qh_map_quotient_map_iff_quasiIso _).2 (hF π)
    exact IsIso.of_isIso_fac_left (α.naturality ((HomotopyCategory.quotient _ _).map π))
  rw [CochainComplex.KFlat.localizerMorphism_functor]
  simpa only [NatTrans.comp_app, associator_hom_app, whiskerLeft_app, Category.id_comp,
    ObjectProperty.ι_obj] using hP

variable [HasDerivedCategory.{w} C] {F} {LF : DerivedCategory C ⥤ DerivedCategory D}
  (α : Qh ⋙ LF ⟶ F.mapHomotopyCategory (.up ℤ) ⋙ Qh)

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HomologicalComplex.HasTensor K L]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure] in
/-- The comparison `LF K ⟶ F K` of a left derived functor with `F` applied termwise, for cochain
complexes `K`. It is the comparison `α` on the homotopy category, between the identifications of
`DerivedCategory.Q` with the quotient functor followed by `DerivedCategory.Qh`. -/
noncomputable def leftDerivedComparison : Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q where
  app K := LF.map ((quotientCompQhIso _).inv.app K) ≫
    α.app ((HomotopyCategory.quotient _ _).obj K) ≫
    Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) ≫
    (quotientCompQhIso _).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K)
  naturality K K' φ := by
    have h₁ := (quotientCompQhIso C).inv.naturality φ
    have h₂ := α.naturality ((HomotopyCategory.quotient _ _).map φ)
    have h₃ := Qh.congr_map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.naturality φ)
    have h₄ := (quotientCompQhIso D).hom.naturality ((F.mapHomologicalComplex (.up ℤ)).map φ)
    simp only [Functor.map_comp] at h₃
    dsimp at h₁ h₂ h₃ h₄ ⊢
    simp only [Category.assoc]
    rw [← LF.map_comp_assoc, h₁, LF.map_comp_assoc, reassoc_of% h₂, reassoc_of% h₃, h₄]

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HomologicalComplex.HasTensor K L]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure] in
lemma leftDerivedComparison_app (K : CochainComplex C ℤ) :
    (leftDerivedComparison α).app K = LF.map ((quotientCompQhIso _).inv.app K) ≫
      α.app ((HomotopyCategory.quotient _ _).obj K) ≫
      Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) ≫
      (quotientCompQhIso _).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
  (rfl)

variable [LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ))]

include hF in
/-- **K-flat left derived functors are absolute.** If `F` sends quasi-isomorphisms between K-flat
complexes to quasi-isomorphisms and `(LF, α)` is a left derived functor of `F` on homotopy
categories followed by `DerivedCategory.Qh`, then for every functor `G` out of `D(D)`, the
composite `LF ⋙ G` is a left derived functor of `F` on homotopy categories followed by
`DerivedCategory.Qh ⋙ G`. -/
theorem isLeftDerivedFunctor_comp_of_isKFlat {E : Type*} [Category* E]
    (G : DerivedCategory D ⥤ E) :
    (LF ⋙ G).IsLeftDerivedFunctor ((associator _ _ _).inv ≫ whiskerRight α G)
      (HomotopyCategory.quasiIso C (.up ℤ)) := by
  rw [isLeftDerivedFunctor_iff_precomp_of_isLocalization (HomotopyCategory.quotient _ _)
    (HomologicalComplex.homotopyEquivalences _ _) _ (HomologicalComplex.quasiIso _ _)]
  have := isLeftDerivedFunctor_precomp_quotient α
  have h := (derives_quotient_comp_mapHomotopyCategory_comp_Qh F hF).isLeftDerivedFunctor_comp
    ((associator _ _ _).hom ≫ whiskerLeft (HomotopyCategory.quotient _ _) α) G
  convert h using 1
  · -- The two functors differ only by associativity.
    exact (Functor.assoc _ _ _).symm
  · ext K
    simp

include hF in
/-- If `F` sends quasi-isomorphisms between K-flat complexes to quasi-isomorphisms and `(LF, α)` is
a left derived functor of `F` on homotopy categories followed by `DerivedCategory.Qh`, then on a
K-flat complex `P` the comparison `LF P ⟶ F P` is an isomorphism. -/
theorem isIso_app_quotient_obj_of_isKFlat (P : CochainComplex C ℤ) [P.IsKFlat] :
    IsIso (α.app ((HomotopyCategory.quotient _ _).obj P)) := by
  have := isLeftDerivedFunctor_precomp_quotient α
  have h := (derives_quotient_comp_mapHomotopyCategory_comp_Qh F hF).isIso'
    ((associator _ _ _).hom ≫ whiskerLeft (HomotopyCategory.quotient _ _) α)
    (CochainComplex.KFlat.mk P)
  rw [CochainComplex.KFlat.localizerMorphism_functor] at h
  simp only [NatTrans.comp_app, associator_hom_app, whiskerLeft_app, Category.id_comp,
    ObjectProperty.ι_obj] at h
  rwa [CochainComplex.KFlat.mk_obj] at h

/-- If `F` sends quasi-isomorphisms between K-flat complexes to quasi-isomorphisms and `(LF, α)` is
a left derived functor of `F` on homotopy categories followed by `DerivedCategory.Qh`, then on a
K-flat complex `P` the left derived functor is `F` applied termwise: `LF P ≅ F P`. -/
noncomputable def leftDerivedKFlatIso (P : CochainComplex C ℤ) [P.IsKFlat] :
    LF.obj (Q.obj P) ≅ Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P) :=
  have := isIso_app_quotient_obj_of_isKFlat hF α P
  LF.mapIso ((quotientCompQhIso _).app P).symm ≪≫
    asIso (α.app ((HomotopyCategory.quotient _ _).obj P)) ≪≫
    Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).app P).symm ≪≫
    (quotientCompQhIso _).app ((F.mapHomologicalComplex (.up ℤ)).obj P)

/-- The forward morphism of `leftDerivedKFlatIso` is the comparison `LF P ⟶ F P`, between the
identifications of `DerivedCategory.Q` with the quotient functor followed by
`DerivedCategory.Qh`. -/
@[simp]
lemma leftDerivedKFlatIso_hom (P : CochainComplex C ℤ) [P.IsKFlat] :
    (leftDerivedKFlatIso hF α P).hom =
      LF.map ((quotientCompQhIso _).inv.app P) ≫
        α.app ((HomotopyCategory.quotient _ _).obj P) ≫
        Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app P) ≫
        (quotientCompQhIso _).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P) :=
  (rfl)

/-- The inverse morphism of `leftDerivedKFlatIso` is the inverse of the comparison `LF P ⟶ F P`,
between the identifications of `DerivedCategory.Q` with the quotient functor followed by
`DerivedCategory.Qh`. -/
lemma leftDerivedKFlatIso_inv (P : CochainComplex C ℤ) [P.IsKFlat] :
    have := isIso_app_quotient_obj_of_isKFlat hF α P
    (leftDerivedKFlatIso hF α P).inv =
      (quotientCompQhIso _).inv.app ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app P) ≫
        CategoryTheory.inv (α.app ((HomotopyCategory.quotient _ _).obj P)) ≫
        LF.map ((quotientCompQhIso _).hom.app P) := by
  simp [leftDerivedKFlatIso]

/-- The isomorphisms `LF P ≅ F P` on K-flat complexes are natural: for a morphism `φ : P ⟶ P'` of
K-flat complexes, `LF` acts on `Q.map φ` as `F` acts termwise on `φ`. -/
@[reassoc]
lemma leftDerivedKFlatIso_hom_naturality {P P' : CochainComplex C ℤ} [P.IsKFlat] [P'.IsKFlat]
    (φ : P ⟶ P') :
    LF.map (Q.map φ) ≫ (leftDerivedKFlatIso hF α P').hom =
      (leftDerivedKFlatIso hF α P).hom ≫ Q.map ((F.mapHomologicalComplex (.up ℤ)).map φ) := by
  simpa only [leftDerivedKFlatIso_hom, ← leftDerivedComparison_app, comp_map] using
    (leftDerivedComparison α).naturality φ

end CategoryTheory.Functor
