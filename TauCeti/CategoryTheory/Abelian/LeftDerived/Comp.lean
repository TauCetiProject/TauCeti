/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import TauCeti.Algebra.Homology.HomotopyCategory.PreservesHomology

import TauCeti.Algebra.Homology.HomotopyCategory.Functor
import TauCeti.CategoryTheory.Abelian.LeftDerived

/-!
# Left derived functors commute with homology-preserving functors

For additive functors `F : C ⥤ D`, `U : D ⥤ E`, and `G : C ⥤ E` between abelian categories, if
`U` preserves homology and `e : F ⋙ U ≅ G`, then `F.leftDerived n ⋙ U ≅ G.leftDerived n`
(`CategoryTheory.Functor.leftDerivedCompIso`). This is the left-derived counterpart of
`CategoryTheory.Functor.rightDerivedCompIso` (with identity on the source category).

The comparison is natural in compatible natural transformations `τ : F₁ ⟶ F₂` and `σ : G₁ ⟶ G₂`
(`CategoryTheory.Functor.leftDerivedCompIso_naturality`) and in the homology-preserving
functor `U` (`CategoryTheory.Functor.leftDerivedCompIso_naturality_right`), and on any projective
resolution `P` of `X` it agrees with `U.mapHomologicalComplexCompHomologyFunctorIso` and
`Functor.mapHomologicalComplexCompIso e` (`leftDerivedCompIso_hom_app_projectiveResolution`).
-/

public section

noncomputable section

open CategoryTheory Category

namespace CategoryTheory.Functor

section Comp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [HasProjectiveResolutions C] [Abelian D] [Abelian E]

/-- **Left derived functors commute with homology-preserving functors.** Given `e : F ⋙ U ≅ G`
with `U` preserving homology, `LₙF ⋙ U ≅ LₙG` for every `n`. -/
def leftDerivedCompIso (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
    (G : C ⥤ E) [G.Additive] (e : F ⋙ U ≅ G) (n : ℕ) :
    F.leftDerived n ⋙ U ≅ G.leftDerived n :=
  -- `LₙF` is `projectiveResolutions C ⋙ F.mapHomotopyCategory _ ⋙ homologyFunctor _ _ n`.
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (projectiveResolutions C ⋙ F.mapHomotopyCategory _)
      (U.mapHomotopyCategoryCompHomologyFunctorIso _ n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight
      (Functor.associator _ _ _ ≪≫
        isoWhiskerLeft (projectiveResolutions C) (Functor.mapHomotopyCategoryCompIso e _)) _

/-- On any projective resolution `P` of `X`, the component of `leftDerivedCompIso` conjugates the
homology-commutation isomorphism of `U` and the complex comparison of `e` by `isoLeftDerivedObj`. -/
@[reassoc]
theorem leftDerivedCompIso_hom_app_projectiveResolution (F : C ⥤ D) [F.Additive]
    (U : D ⥤ E) [U.Additive] [U.PreservesHomology] (G : C ⥤ E) [G.Additive] (e : F ⋙ U ≅ G)
    (n : ℕ) {X : C} (P : ProjectiveResolution X) :
    (F.leftDerivedCompIso U G e n).hom.app X ≫ (P.isoLeftDerivedObj G n).hom =
      U.map (P.isoLeftDerivedObj F n).hom ≫
        (U.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app
          ((F.mapHomologicalComplex (.down ℕ)).obj P.complex) ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso e (.down ℕ)).hom.app P.complex) n := by
  let hU := (U.mapHomotopyCategoryCompHomologyFunctorIso (.down ℕ) n).inv
  let he := (Functor.mapHomotopyCategoryCompIso e (.down ℕ)).hom
  let q := HomotopyCategory.quotient E (.down ℕ)
  let hE := HomotopyCategory.homologyFunctor E (.down ℕ) n
  let hF := HomotopyCategory.homologyFunctorFactors E (.down ℕ) n
  have h1 : U.map ((HomotopyCategory.homologyFunctor D (.down ℕ) n).map
        ((F.mapHomotopyCategory (.down ℕ)).map P.iso.hom)) ≫
      hU.app ((F.mapHomotopyCategory (.down ℕ)).obj
        ((HomotopyCategory.quotient C (.down ℕ)).obj P.complex)) =
      hU.app ((F.mapHomotopyCategory (.down ℕ)).obj ((projectiveResolutions C).obj X)) ≫
        hE.map ((U.mapHomotopyCategory (.down ℕ)).map
          ((F.mapHomotopyCategory (.down ℕ)).map P.iso.hom)) :=
    hU.naturality ((F.mapHomotopyCategory (.down ℕ)).map P.iso.hom)
  have h2 : (U.mapHomotopyCategory (.down ℕ)).map
        ((F.mapHomotopyCategory (.down ℕ)).map P.iso.hom) ≫
      he.app ((HomotopyCategory.quotient C (.down ℕ)).obj P.complex) =
      he.app ((projectiveResolutions C).obj X) ≫
        (G.mapHomotopyCategory (.down ℕ)).map P.iso.hom :=
    he.naturality P.iso.hom
  dsimp only [Functor.mapHomotopyCategory_obj] at h1
  -- Unfold `leftDerivedCompIso` and `isoLeftDerivedObj` into their homotopy-category components.
  -- Pass `P.iso.hom` across `U`'s homology comparison (`h1`) and across the comparison `he` of
  -- `e` (`h2`). Then `homologyFunctorFactors` naturality (`hfac`) lands in native homology.
  dsimp only [leftDerived, leftDerivedToHomotopyCategory, comp_obj, mapHomotopyCategory_obj,
    HomologicalComplex.homologyFunctor_obj, leftDerivedCompIso, associator, Iso.symm_mk,
    Iso.trans_hom, isoWhiskerLeft_hom, Iso.symm_hom, isoWhiskerRight_hom, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, ProjectiveResolution.isoLeftDerivedObj,
    ProjectiveResolution.isoLeftDerivedToHomotopyCategoryObj, mapIso_hom, Iso.app_hom]
  simp only [Functor.map_comp, id_comp, assoc]
  rw [← hE.map_comp_assoc, ← h2, hE.map_comp_assoc, ← reassoc_of% h1]
  simp only [hU, he, mapHomotopyCategoryCompHomologyFunctorIso_inv_app,
    mapHomotopyCategoryCompIso_hom_app_quotient_obj,
    mapHomotopyCategoryFactors_hom_app, Functor.comp_obj, Functor.mapHomotopyCategory_obj,
    HomotopyCategory.quotient_obj_as, Functor.map_id, id_comp, assoc]
  have hfac : hE.map (q.map ((Functor.mapHomologicalComplexCompIso e (.down ℕ)).hom.app P.complex))
        ≫ hF.hom.app ((G.mapHomologicalComplex (.down ℕ)).obj P.complex) =
      hF.hom.app ((U.mapHomologicalComplex (.down ℕ)).obj
        ((F.mapHomologicalComplex (.down ℕ)).obj P.complex)) ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso e (.down ℕ)).hom.app P.complex) n :=
    hF.hom.naturality ((Functor.mapHomologicalComplexCompIso e (.down ℕ)).hom.app P.complex)
  rw [hfac, Iso.inv_hom_id_app_assoc]

/-- Naturality of `leftDerivedCompIso` in compatible natural transformations `τ : F₁ ⟶ F₂` and
`σ : G₁ ⟶ G₂`. -/
@[reassoc]
theorem leftDerivedCompIso_naturality {F₁ F₂ : C ⥤ D} {G₁ G₂ : C ⥤ E}
    [F₁.Additive] [F₂.Additive] [G₁.Additive] [G₂.Additive]
    (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
    (e₁ : F₁ ⋙ U ≅ G₁) (e₂ : F₂ ⋙ U ≅ G₂) (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂)
    (h : whiskerRight τ U ≫ e₂.hom = e₁.hom ≫ σ) (n : ℕ) :
    whiskerRight (NatTrans.leftDerived τ n) U ≫ (F₂.leftDerivedCompIso U G₂ e₂ n).hom =
      (F₁.leftDerivedCompIso U G₁ e₁ n).hom ≫ NatTrans.leftDerived σ n := by
  ext X
  let P := projectiveResolution X
  rw [← cancel_mono (P.isoLeftDerivedObj G₂ n).hom]
  simp only [NatTrans.comp_app, whiskerRight_app, assoc,
    leftDerivedCompIso_hom_app_projectiveResolution,
    leftDerivedCompIso_hom_app_projectiveResolution_assoc,
    ProjectiveResolution.leftDerived_app_comp_isoLeftDerivedObj_hom]
  rw [← U.map_comp_assoc, P.leftDerived_app_comp_isoLeftDerivedObj_hom, U.map_comp_assoc]
  have hU := (U.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality
    ((NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex)
  dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at hU
  have hcomp :
      ((U.mapHomologicalComplex (.down ℕ)).map
        ((NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex)) ≫
        (Functor.mapHomologicalComplexCompIso e₂ (.down ℕ)).hom.app P.complex =
      (Functor.mapHomologicalComplexCompIso e₁ (.down ℕ)).hom.app P.complex ≫
        (NatTrans.mapHomologicalComplex σ (.down ℕ)).app P.complex := by
    ext i
    simpa only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplexCompIso_hom_app_f,
      NatTrans.comp_app, whiskerRight_app] using NatTrans.congr_app h (P.complex.X i)
  have hhom := congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hcomp
  simp only [HomologicalComplex.homologyMap_comp] at hhom
  rw [reassoc_of% hU, hhom]

/-- Naturality of `leftDerivedCompIso` in the homology-preserving functor: for compatible natural
transformations `σ : U₁ ⟶ U₂` and `τ : G₁ ⟶ G₂`, whiskering `LₙF` with `σ` corresponds to
`Lₙτ`. -/
@[reassoc]
theorem leftDerivedCompIso_naturality_right (F : C ⥤ D) [F.Additive] {U₁ U₂ : D ⥤ E}
    [U₁.Additive] [U₁.PreservesHomology] [U₂.Additive] [U₂.PreservesHomology]
    {G₁ G₂ : C ⥤ E} [G₁.Additive] [G₂.Additive]
    (e₁ : F ⋙ U₁ ≅ G₁) (e₂ : F ⋙ U₂ ≅ G₂) (σ : U₁ ⟶ U₂) (τ : G₁ ⟶ G₂)
    (h : whiskerLeft F σ ≫ e₂.hom = e₁.hom ≫ τ) (n : ℕ) :
    whiskerLeft (F.leftDerived n) σ ≫ (F.leftDerivedCompIso U₂ G₂ e₂ n).hom =
      (F.leftDerivedCompIso U₁ G₁ e₁ n).hom ≫ NatTrans.leftDerived τ n := by
  ext X
  let P := projectiveResolution X
  rw [← cancel_mono (P.isoLeftDerivedObj G₂ n).hom]
  simp only [NatTrans.comp_app, whiskerLeft_app, assoc,
    leftDerivedCompIso_hom_app_projectiveResolution,
    ProjectiveResolution.leftDerived_app_comp_isoLeftDerivedObj_hom,
    leftDerivedCompIso_hom_app_projectiveResolution_assoc]
  -- Move `σ` past `U₁.map` and then past the homology comparison of `U₁` and `U₂`.
  rw [← σ.naturality_assoc]
  dsimp only [HomologicalComplex.homologyFunctor_obj]
  rw [NatTrans.app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc]
  -- It remains to compare the induced maps on homology, which holds already on complexes.
  have hcomp :
      (NatTrans.mapHomologicalComplex σ (.down ℕ)).app
          ((F.mapHomologicalComplex (.down ℕ)).obj P.complex) ≫
        (Functor.mapHomologicalComplexCompIso e₂ (.down ℕ)).hom.app P.complex =
      (Functor.mapHomologicalComplexCompIso e₁ (.down ℕ)).hom.app P.complex ≫
        (NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex := by
    ext i
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      Functor.mapHomologicalComplexCompIso_hom_app_f]
    exact NatTrans.congr_app h (P.complex.X i)
  simp only [← HomologicalComplex.homologyMap_comp, hcomp]

end Comp

end CategoryTheory.Functor
