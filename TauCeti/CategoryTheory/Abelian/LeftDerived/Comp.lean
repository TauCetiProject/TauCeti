/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import TauCeti.Algebra.Homology.HomotopyCategory.PreservesHomology
public import TauCeti.Algebra.Homology.Opposite

import TauCeti.Algebra.Homology.Additive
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

Dually, for `V : B ⥤ C` preserving homology and projective objects (for instance an equivalence of
abelian categories) and `e : V ⋙ F ≅ G`, computing `LₙF` on the image under `V` of a projective
resolution gives `V ⋙ LₙF ≅ LₙG` (`CategoryTheory.Functor.leftDerivedPrecompIso`), again natural in
compatible natural transformations (`CategoryTheory.Functor.leftDerivedPrecompIso_naturality`).

The augmentation of the image of a projective resolution is the image of its augmentation
(`CategoryTheory.Functor.mapProjectiveResolution_π_f_zero`).

In degree zero both comparisons are compatible with the canonical maps `L₀F ⟶ F` and `L₀G ⟶ G`
(`CategoryTheory.Functor.leftDerivedCompIso_zero_hom_comp_fromLeftDerivedZero` and
`CategoryTheory.Functor.leftDerivedPrecompIso_zero_hom_comp_fromLeftDerivedZero`).

For a contravariant functor `H : Dᵒᵖ ⥤ E` preserving homology and a projective resolution `P` of
`X`, `H(LₙF X)` is the `n`-th cohomology of the complex `H(F P)`
(`CategoryTheory.ProjectiveResolution.opLeftDerivedObjIso`), naturally in `X` and `P`. For
`H = Hom(-, E)` with `E` injective, this computes the dual of a left derived functor.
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
        (NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex :=
    NatTrans.mapHomologicalComplex_app_comp_mapHomologicalComplexCompIso_hom_app e₁ e₂ h _ P.complex
  simp only [← HomologicalComplex.homologyMap_comp, hcomp]

/-- In degree zero, `leftDerivedCompIso` is compatible with the canonical maps `L₀F ⟶ F` and
`L₀G ⟶ G`: it lies over `e : F ⋙ U ≅ G`. -/
@[reassoc]
theorem leftDerivedCompIso_zero_hom_comp_fromLeftDerivedZero (F : C ⥤ D) [F.Additive]
    (U : D ⥤ E) [U.Additive] [U.PreservesHomology] (G : C ⥤ E) [G.Additive] (e : F ⋙ U ≅ G) :
    (F.leftDerivedCompIso U G e 0).hom ≫ G.fromLeftDerivedZero =
      whiskerRight F.fromLeftDerivedZero U ≫ e.hom := by
  ext X
  let P := projectiveResolution X
  -- The class map of the degree-zero cycles of `F(P)` is epi, and stays so after applying `U`.
  rw [← cancel_epi (U.map (((F.mapHomologicalComplex _).obj P.complex).homologyπ 0 ≫
    (P.isoLeftDerivedObj F 0).inv))]
  have h := leftDerivedCompIso_hom_app_projectiveResolution F U G e 0 P
  rw [← Iso.eq_comp_inv] at h
  simp only [NatTrans.comp_app, whiskerRight_app, h, assoc, ← U.map_comp_assoc,
    P.homologyπ_isoLeftDerivedObj_inv_fromLeftDerivedZero_app F]
  rw [Iso.inv_hom_id, comp_id,
    map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc,
    HomologicalComplex.homologyπ_naturality_assoc,
    P.homologyπ_isoLeftDerivedObj_inv_fromLeftDerivedZero_app G,
    HomologicalComplex.cyclesMap_i_assoc, mapCyclesIso_inv_comp_iCycles_assoc,
    mapHomologicalComplexCompIso_hom_app_f, U.map_comp, assoc]
  exact congrArg (_ ≫ ·) (e.hom.naturality (P.π.f 0)).symm

end Comp

section Precomp

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]

/-- The augmentation of the image of a projective resolution `P` under a functor `V` preserving
homology and projective objects is the image of the augmentation of `P`. -/
-- The two sides have the same type because `(single₀ C).obj (V.obj X)` and `V` applied to
-- `(single₀ B).obj X` are both `V.obj X` in degree `0`, by definition.
theorem mapProjectiveResolution_π_f_zero
    [Limits.HasZeroObject B] [Preadditive B] [Limits.HasZeroObject C] [Preadditive C]
    [CategoryWithHomology C] (V : B ⥤ C) [V.Additive] [V.PreservesHomology]
    [V.PreservesProjectiveObjects] {X : B} (P : ProjectiveResolution X) :
    (V.mapProjectiveResolution P).π.f 0 = V.map (P.π.f 0) := by
  simp only [mapProjectiveResolution_π, HomologicalComplex.comp_f,
    mapHomologicalComplex_map_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Functor.map_id, Iso.refl_inv]
  -- The remaining factors are identities of `V X`, written as a degree of a single complex.
  exact (congrArg (V.map (P.π.f 0) ≫ ·) (comp_id (𝟙 (V.obj X)))).trans (comp_id _)

/-- A functor preserving homology and projective objects sends a chain map lifting `f` between
projective resolutions to a chain map lifting `V.map f` between the image resolutions. -/
theorem mapHomologicalComplex_map_f_zero_comp_mapProjectiveResolution_π_f_zero
    [Limits.HasZeroObject B] [Preadditive B] [Limits.HasZeroObject C] [Preadditive C]
    [CategoryWithHomology C] (V : B ⥤ C) [V.Additive] [V.PreservesHomology]
    [V.PreservesProjectiveObjects]
    {X Y : B} (f : X ⟶ Y) (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) :
    ((V.mapHomologicalComplex _).map φ).f 0 ≫ (V.mapProjectiveResolution Q).π.f 0 =
      (V.mapProjectiveResolution P).π.f 0 ≫ V.map f := by
  rw [mapProjectiveResolution_π_f_zero, mapProjectiveResolution_π_f_zero,
    mapHomologicalComplex_map_f]
  exact (V.map_comp _ _).symm.trans ((congrArg V.map comm).trans (V.map_comp _ _))

variable [Abelian B] [HasProjectiveResolutions B] [Abelian C] [HasProjectiveResolutions C]
  [Abelian D] {V : B ⥤ C} [V.Additive] [V.PreservesHomology] [V.PreservesProjectiveObjects]
  {F : C ⥤ D} [F.Additive] {G : B ⥤ D} [G.Additive]

/-- The comparison `LₙF(V X) ≅ LₙG(X)` computed on a projective resolution `P` of `X`. -/
private def precompIsoOfResolution (e : V ⋙ F ≅ G) (n : ℕ) {X : B}
    (P : ProjectiveResolution X) : (F.leftDerived n).obj (V.obj X) ≅ (G.leftDerived n).obj X :=
  (V.mapProjectiveResolution P).isoLeftDerivedObj F n ≪≫
    (HomologicalComplex.homologyFunctor D _ n).mapIso
      ((Functor.mapHomologicalComplexCompIso e _).app P.complex) ≪≫
    (P.isoLeftDerivedObj G n).symm

private theorem precompIsoOfResolution_naturality (e : V ⋙ F ≅ G) (n : ℕ) {X Y : B}
    (f : X ⟶ Y) (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) :
    (F.leftDerived n).map (V.map f) ≫ (precompIsoOfResolution e n Q).hom =
      (precompIsoOfResolution e n P).hom ≫ (G.leftDerived n).map f := by
  rw [← cancel_mono (Q.isoLeftDerivedObj G n).hom]
  simp only [precompIsoOfResolution, Iso.trans_hom, Iso.symm_hom, assoc, Iso.inv_hom_id,
    comp_id, ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ comm G n,
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality_assoc (V.map f)
      (V.mapProjectiveResolution P) (V.mapProjectiveResolution Q) _
      (V.mapHomologicalComplex_map_f_zero_comp_mapProjectiveResolution_π_f_zero f P Q φ comm)
      F n,
    Iso.inv_hom_id_assoc]
  congr 1
  dsimp only [Functor.mapIso, Iso.app, Functor.comp_map]
  -- The two middle objects agree only up to unfolding `Functor.comp_obj`, so `rw` with
  -- `Functor.map_comp` cannot match; the composites are compared by unification instead.
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n
  exact (H.map_comp _ _).symm.trans ((congrArg H.map
    ((mapHomologicalComplexCompIso e _).hom.naturality φ)).trans (H.map_comp _ _))

variable (V) in
/-- **Left derived functors commute with precomposition by exact functors preserving
projectives.** Given `e : V ⋙ F ≅ G` with `V` preserving homology and projective objects,
`V ⋙ LₙF ≅ LₙG` for every `n`. Typical examples of `V` are equivalences of abelian categories. -/
def leftDerivedPrecompIso (e : V ⋙ F ≅ G) (n : ℕ) :
    V ⋙ F.leftDerived n ≅ G.leftDerived n :=
  NatIso.ofComponents (fun X ↦ precompIsoOfResolution e n (projectiveResolution X))
    fun f ↦ precompIsoOfResolution_naturality e n f _ _ _
      (ProjectiveResolution.lift_commutes_zero f (projectiveResolution _) (projectiveResolution _))

/-- On any projective resolution `P` of `X`, the component of `leftDerivedPrecompIso` is the
complex comparison of `e`, conjugated by `isoLeftDerivedObj` for `P` and its image under `V`. -/
@[reassoc]
theorem leftDerivedPrecompIso_hom_app_projectiveResolution (e : V ⋙ F ≅ G) (n : ℕ) {X : B}
    (P : ProjectiveResolution X) :
    (leftDerivedPrecompIso V e n).hom.app X ≫ (P.isoLeftDerivedObj G n).hom =
      ((V.mapProjectiveResolution P).isoLeftDerivedObj F n).hom ≫
        HomologicalComplex.homologyMap
          ((mapHomologicalComplexCompIso e _).hom.app P.complex) n := by
  have h := precompIsoOfResolution_naturality e n (𝟙 X) (projectiveResolution X) P _
    (ProjectiveResolution.lift_commutes_zero (𝟙 X) (projectiveResolution X) P)
  simp only [Functor.map_id, id_comp, comp_id] at h
  simp only [leftDerivedPrecompIso, NatIso.ofComponents_hom_app]
  rw [← h]
  simp only [precompIsoOfResolution, Iso.trans_hom, Iso.symm_hom, assoc, Iso.inv_hom_id, comp_id]
  -- The complex comparison is stated between complexes that agree only up to unfolding
  -- `Functor.comp_obj`, so `rw` cannot match `Functor.mapIso_hom`; the two lemmas are applied by
  -- unification instead.
  exact congrArg (_ ≫ ·)
    ((Functor.mapIso_hom _ _).trans (HomologicalComplex.homologyFunctor_map _ _ _ _))

/-- Naturality of `leftDerivedPrecompIso` in compatible natural transformations `τ : F₁ ⟶ F₂` and
`σ : G₁ ⟶ G₂`. -/
@[reassoc]
theorem leftDerivedPrecompIso_naturality {F₁ F₂ : C ⥤ D} {G₁ G₂ : B ⥤ D}
    [F₁.Additive] [F₂.Additive] [G₁.Additive] [G₂.Additive]
    (e₁ : V ⋙ F₁ ≅ G₁) (e₂ : V ⋙ F₂ ≅ G₂) (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂)
    (h : whiskerLeft V τ ≫ e₂.hom = e₁.hom ≫ σ) (n : ℕ) :
    whiskerLeft V (NatTrans.leftDerived τ n) ≫ (leftDerivedPrecompIso V e₂ n).hom =
      (leftDerivedPrecompIso V e₁ n).hom ≫ NatTrans.leftDerived σ n := by
  ext X
  let P := projectiveResolution X
  rw [← cancel_mono (P.isoLeftDerivedObj G₂ n).hom]
  simp only [NatTrans.comp_app, whiskerLeft_app, assoc,
    leftDerivedPrecompIso_hom_app_projectiveResolution,
    leftDerivedPrecompIso_hom_app_projectiveResolution_assoc,
    ProjectiveResolution.leftDerived_app_comp_isoLeftDerivedObj_hom]
  have hc : (NatTrans.mapHomologicalComplex τ _).app (V.mapProjectiveResolution P).complex ≫
      (mapHomologicalComplexCompIso e₂ _).hom.app P.complex =
      (mapHomologicalComplexCompIso e₁ _).hom.app P.complex ≫
        (NatTrans.mapHomologicalComplex σ _).app P.complex :=
    NatTrans.mapHomologicalComplex_app_comp_mapHomologicalComplexCompIso_hom_app e₁ e₂ h _ P.complex
  -- The intermediate complexes agree only up to unfolding `Functor.comp_obj` and
  -- `Functor.mapProjectiveResolution_complex`, so `rw` cannot match the composites. They are
  -- reassociated and compared through `homologyMap_comp` by unification instead.
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((V.mapProjectiveResolution P).leftDerived_app_comp_isoLeftDerivedObj_hom τ n)).trans
      ((assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
          ((congrArg (HomologicalComplex.homologyMap · n) hc).trans
            (HomologicalComplex.homologyMap_comp _ _ n)))).trans (assoc _ _ _).symm)))

/-- In degree zero, `leftDerivedPrecompIso` is compatible with the canonical maps `L₀F ⟶ F` and
`L₀G ⟶ G`: it lies over `e : V ⋙ F ≅ G`. -/
@[reassoc]
theorem leftDerivedPrecompIso_zero_hom_comp_fromLeftDerivedZero (e : V ⋙ F ≅ G) :
    (leftDerivedPrecompIso V e 0).hom ≫ G.fromLeftDerivedZero =
      whiskerLeft V F.fromLeftDerivedZero ≫ e.hom := by
  ext X
  let P := projectiveResolution X
  let Q := V.mapProjectiveResolution P
  -- The comparison of complexes, stated with source `F(V(P))` written through `Q`.
  let ψ : (F.mapHomologicalComplex _).obj Q.complex ⟶ (G.mapHomologicalComplex _).obj P.complex :=
    (mapHomologicalComplexCompIso e _).hom.app P.complex
  have hψ : ψ.f 0 = e.hom.app (P.complex.X 0) := mapHomologicalComplexCompIso_hom_app_f e _ _ _
  have h : (leftDerivedPrecompIso V e 0).hom.app X ≫ (P.isoLeftDerivedObj G 0).hom =
      (Q.isoLeftDerivedObj F 0).hom ≫ HomologicalComplex.homologyMap ψ 0 :=
    leftDerivedPrecompIso_hom_app_projectiveResolution e 0 P
  have hπ : Q.π.f 0 = V.map (P.π.f 0) := V.mapProjectiveResolution_π_f_zero P
  rw [← Iso.eq_comp_inv] at h
  rw [← cancel_epi (((F.mapHomologicalComplex _).obj Q.complex).homologyπ 0 ≫
    (Q.isoLeftDerivedObj F 0).inv)]
  simp only [NatTrans.comp_app, whiskerLeft_app, h, assoc, Iso.inv_hom_id_assoc,
    Q.homologyπ_isoLeftDerivedObj_inv_fromLeftDerivedZero_app_assoc F,
    HomologicalComplex.homologyπ_naturality_assoc,
    P.homologyπ_isoLeftDerivedObj_inv_fromLeftDerivedZero_app G,
    HomologicalComplex.cyclesMap_i_assoc, hψ, hπ]
  exact congrArg (_ ≫ ·) (e.hom.naturality (P.π.f 0)).symm

end Precomp

end CategoryTheory.Functor

namespace CategoryTheory.ProjectiveResolution

open Opposite HomologicalComplex

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [HasProjectiveResolutions C] [Abelian D] [Abelian E]

/-- **Exact contravariant functors turn left derived functors into cohomology.** For `F` additive
and `H` a contravariant functor preserving homology, `H(LₙF X)` is the `n`-th cohomology of
`H(F P)`, for any projective resolution `P` of `X`. -/
def opLeftDerivedObjIso {X : C} (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]
    (H : Dᵒᵖ ⥤ E) [H.Additive] [H.PreservesHomology] (n : ℕ) :
    H.obj (op ((F.leftDerived n).obj X)) ≅
      (((F.op ⋙ H).mapHomologicalComplex (ComplexShape.down ℕ).symm).obj P.complex.op).homology n :=
  H.mapIso (P.isoLeftDerivedObj F n).op.symm ≪≫ opHomologyCompIso (Iso.refl (F.op ⋙ H)) P.complex n

/-- `opLeftDerivedObjIso` is the image under `H` of the computation of `LₙF X` on `P`, followed by
the comparison of `H` with homology. -/
@[reassoc]
theorem opLeftDerivedObjIso_hom {X : C} (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]
    (H : Dᵒᵖ ⥤ E) [H.Additive] [H.PreservesHomology] (n : ℕ) :
    (P.opLeftDerivedObjIso F H n).hom = H.map (P.isoLeftDerivedObj F n).inv.op ≫
      (opHomologyCompIso (Iso.refl (F.op ⋙ H)) P.complex n).hom :=
  (rfl)

/-- `opLeftDerivedObjIso` is natural in `X`, for a chain map between the resolutions which
lifts the given map. -/
@[reassoc]
theorem opLeftDerivedObjIso_hom_naturality {X Y : C} (f : X ⟶ Y) (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (φ : P.complex ⟶ Q.complex)
    (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) (F : C ⥤ D) [F.Additive]
    (H : Dᵒᵖ ⥤ E) [H.Additive] [H.PreservesHomology] (n : ℕ) :
    H.map ((F.leftDerived n).map f).op ≫ (P.opLeftDerivedObjIso F H n).hom =
      (Q.opLeftDerivedObjIso F H n).hom ≫ homologyMap
        (((F.op ⋙ H).mapHomologicalComplex (ComplexShape.down ℕ).symm).map
          ((opFunctor C (ComplexShape.down ℕ)).map φ.op)) n := by
  have h : ((F.leftDerived n).map f).op ≫ (P.isoLeftDerivedObj F n).inv.op =
      (Q.isoLeftDerivedObj F n).inv.op ≫
        (homologyMap ((F.mapHomologicalComplex (.down ℕ)).map φ) n).op :=
    congrArg Quiver.Hom.op (P.isoLeftDerivedObj_inv_naturality f Q φ comm F n)
  rw [opLeftDerivedObjIso_hom, opLeftDerivedObjIso_hom, ← H.map_comp_assoc, h,
    H.map_comp_assoc, assoc, opHomologyCompIso_naturality_complex (Iso.refl (F.op ⋙ H)) φ n]

end CategoryTheory.ProjectiveResolution
