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
import TauCeti.Algebra.Homology.DerivedCategory.Localization
import TauCeti.CategoryTheory.Functor.Derived.LeftDerived.Precomp
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Left derived functors computed by K-flat complexes

Let `C` be a monoidal abelian category in which K-flat complexes form a left derivability
structure, and let `F : C ⥤ D` be an additive functor to an abelian category that sends
quasi-isomorphisms between K-flat complexes to quasi-isomorphisms. Then:

* the K-flat localizer morphism derives termwise `F` followed by any functor inverting
  quasi-isomorphisms (`CategoryTheory.Functor.derives_mapHomologicalComplex_comp_of_isKFlat`);
* `F` on homotopy categories, followed by `DerivedCategory.Qh`, has a left derived functor
  `D(C) ⥤ D(D)` with respect to quasi-isomorphisms
  (`CategoryTheory.Functor.hasLeftDerivedFunctor_mapHomotopyCategory_comp_Qh_of_isKFlat`);
* every such left derived functor is absolute, i.e. stays a left derived functor after
  postcomposition with an arbitrary functor
  (`CategoryTheory.Functor.isLeftDerivedFunctor_comp_of_isKFlat`), and its comparison map is an
  isomorphism on K-flat complexes
  (`CategoryTheory.Functor.isIso_app_quotient_obj_of_isKFlat`).

The derived functor is taken on the homotopy category, so that it can be compared with right
derived functors defined there; the passage between cochain complexes and the homotopy category
uses `CategoryTheory.Functor.isLeftDerivedFunctor_iff_precomp_of_isLocalization`.
-/

public section

open CategoryTheory DerivedCategory

universe w w'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HomologicalComplex.HasTensor K L] [Category* D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  (hF : ∀ {P P' : CochainComplex C ℤ} [P.IsKFlat] [P'.IsKFlat] (g : P ⟶ P') [QuasiIso g],
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map g))

section Derives

variable {H : Type*} [Category* H] (G : CochainComplex D ℤ ⥤ H)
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

variable [HasDerivedCategory.{w'} D]

include hF in
/-- The K-flat localizer morphism derives the quotient functor to the homotopy category followed
by `F` on homotopy categories and `DerivedCategory.Qh`. -/
private lemma derives_quotient_comp_mapHomotopyCategory_comp_Qh :
    (CochainComplex.KFlat.localizerMorphism C).Derives
      (HomotopyCategory.quotient C (.up ℤ) ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ Qh) :=
  F.derives_mapHomologicalComplex_comp_of_isKFlat hF (HomotopyCategory.quotient _ _ ⋙ Qh)
    (Localization.inverts _ _)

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

variable [HasDerivedCategory.{w} C] {F} {LF : DerivedCategory C ⥤ DerivedCategory D}
  (α : Qh ⋙ LF ⟶ F.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  [LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ))]

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HomologicalComplex.HasTensor K L]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure] in
/-- A left derived functor on the homotopy category is also a left derived functor on cochain
complexes, along the quotient functor to the homotopy category followed by
`DerivedCategory.Qh`. -/
private lemma isLeftDerivedFunctor_precomp_quotient :
    LF.IsLeftDerivedFunctor
      ((associator _ _ _).hom ≫ whiskerLeft (HomotopyCategory.quotient _ _) α)
      (HomologicalComplex.quasiIso C (.up ℤ)) :=
  (isLeftDerivedFunctor_iff_precomp_of_isLocalization (HomotopyCategory.quotient _ _)
    (HomologicalComplex.homotopyEquivalences _ _) (HomotopyCategory.quasiIso _ _) _ _).1
    inferInstance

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
  · rfl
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

end CategoryTheory.Functor
