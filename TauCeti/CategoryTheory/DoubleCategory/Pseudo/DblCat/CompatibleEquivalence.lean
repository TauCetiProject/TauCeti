/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Doctrinal
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Unpacked equivalences in `DblCat`

This module proves Shulman's unpacked characterization of equivalences of pseudo double
categories in the strict `2`-category `DblCat` [Sh, Theorem 7.8]:

* `TauCeti.DblCat.CompatibleEquivalences`: ordinary equivalences on tight categories and
  categories of loose arrows whose inverse functors strictly preserve `src` and `tgt` and whose
  units agree over `src` and `tgt`.
* `TauCeti.DblCat.CompatibleEquivalences.pseudoInverse` and
  `TauCeti.DblCat.CompatibleEquivalences.toEquivalence`: constructing a pseudo double inverse and
  a `Bicategory.Equivalence D E` from `CompatibleEquivalences F`.
* `TauCeti.DblCat.compatibleEquivalencesEquiv` and
  `TauCeti.DblCat.exists_equivalence_hom_eq_iff_nonempty_compatibleEquivalences`: round-trip
  equivalence `{ e : Bicategory.Equivalence D E // e.hom = F } ≃ CompatibleEquivalences F` and
  characterization of equivalences in `DblCat`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), Theorem 7.8.
-/

public section

universe u v w x u' v'

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}}

/-- Unpacked equivalence data for a pseudo double functor `F : D ⟶ E` (Shulman [Sh, Theorem 7.8]):
ordinary equivalences on tight categories and on categories of loose arrows whose inverse functors
commute strictly with `src` and `tgt` and whose units agree over `src` and `tgt`. -/
structure CompatibleEquivalences (F : D ⟶ E) where
  /-- The equivalence on tight categories. -/
  tight : CategoryTheory.Equivalence D E
  /-- The equivalence on categories of loose arrows. -/
  looseArrow : CategoryTheory.Equivalence (LooseArrow D) (LooseArrow E)
  /-- The forward tight functor is `F.toFunctor`. -/
  tight_functor : tight.functor = F.toFunctor
  /-- The forward loose-arrow functor is `F.mapLooseArrow`. -/
  looseArrow_functor : looseArrow.functor = F.toPrelaxDoubleFunctor.mapLooseArrow
  /-- The inverse loose-arrow functor commutes strictly with `src`. -/
  inverse_src :
    looseArrow.inverse ⋙ PseudoDoubleCategory.src D =
      PseudoDoubleCategory.src E ⋙ tight.inverse
  /-- The inverse loose-arrow functor commutes strictly with `tgt`. -/
  inverse_tgt :
    looseArrow.inverse ⋙ PseudoDoubleCategory.tgt D =
      PseudoDoubleCategory.tgt E ⋙ tight.inverse
  /-- Left frame compatibility of the loose-arrow unit with the tight unit. -/
  unitIso_hom_left : ∀ X : LooseArrow D,
    (looseArrow.unitIso.hom.app X).left ≍ tight.unitIso.hom.app X.src
  /-- Right frame compatibility of the loose-arrow unit with the tight unit. -/
  unitIso_hom_right : ∀ X : LooseArrow D,
    (looseArrow.unitIso.hom.app X).right ≍ tight.unitIso.hom.app X.tgt

namespace CompatibleEquivalences

/-- Two `CompatibleEquivalences` for `F` are equal when their tight and loose-arrow equivalences
are equal. -/
@[ext]
theorem ext {F : D ⟶ E} {C₁ C₂ : CompatibleEquivalences F}
    (ht : C₁.tight = C₂.tight) (hl : C₁.looseArrow = C₂.looseArrow) : C₁ = C₂ := by
  cases C₁
  cases C₂
  dsimp only at ht hl
  subst ht hl
  rfl

private theorem counitIso_hom_proj {F : D ⟶ E} (C : CompatibleEquivalences F)
    (P : LooseArrow D ⥤ D) (Q : LooseArrow E ⥤ E)
    (hF : F.toPrelaxDoubleFunctor.mapLooseArrow ⋙ Q = P ⋙ F.toFunctor)
    (hinv : C.looseArrow.inverse ⋙ P = Q ⋙ C.tight.inverse)
    (hunit : ∀ X : LooseArrow D,
      P.map (C.looseArrow.unitIso.hom.app X) ≍ C.tight.unitIso.hom.app (P.obj X))
    (Y : LooseArrow E) :
    Q.map (C.looseArrow.counitIso.hom.app Y) ≍ C.tight.counitIso.hom.app (Q.obj Y) := by
  have hL : C.looseArrow.functor ⋙ Q = P ⋙ C.tight.functor := by
    rw [C.looseArrow_functor, C.tight_functor, hF]
  have hs : P.obj (C.looseArrow.inverse.obj Y) = C.tight.inverse.obj (Q.obj Y) :=
    Functor.congr_obj hinv Y
  have hdom : Q.obj (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)) =
      C.tight.functor.obj (C.tight.inverse.obj (Q.obj Y)) :=
    (Functor.congr_obj hL _).trans (congrArg C.tight.functor.obj hs)
  let εQ : C.tight.functor.obj (C.tight.inverse.obj (Q.obj Y)) ⟶ Q.obj Y :=
    eqToHom hdom.symm ≫ Q.map (C.looseArrow.counitIso.hom.app Y)
  have htri : P.map (C.looseArrow.unitIso.hom.app (C.looseArrow.inverse.obj Y)) ≫
      P.map (C.looseArrow.inverse.map (C.looseArrow.counitIso.hom.app Y)) =
      𝟙 (P.obj (C.looseArrow.inverse.obj Y)) := by
    simp [← P.map_comp, CategoryTheory.Equivalence.unit_inverse_comp]
  have hs' : P.obj (C.looseArrow.inverse.obj
        (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y))) =
      C.tight.inverse.obj (C.tight.functor.obj (C.tight.inverse.obj (Q.obj Y))) :=
    (Functor.congr_obj hinv _).trans (congrArg C.tight.inverse.obj hdom)
  have hmap : P.map (C.looseArrow.inverse.map (C.looseArrow.counitIso.hom.app Y)) =
      eqToHom hs' ≫ C.tight.inverse.map εQ ≫ eqToHom hs.symm := by
    have hnat := Functor.congr_hom hinv (C.looseArrow.counitIso.hom.app Y)
    dsimp only [Functor.comp_map] at hnat
    have hq : Q.map (C.looseArrow.counitIso.hom.app Y) = eqToHom hdom ≫ εQ := by simp [εQ]
    rw [hnat, hq, C.tight.inverse.map_comp, eqToHom_map]
    simp [Category.assoc]
  have hu : P.map (C.looseArrow.unitIso.hom.app (C.looseArrow.inverse.obj Y)) =
      eqToHom hs ≫ C.tight.unitIso.hom.app (C.tight.inverse.obj (Q.obj Y)) ≫
        eqToHom hs'.symm :=
    (conj_eqToHom_iff_heq' _ _ hs hs'.symm).mpr
      ((hunit (C.looseArrow.inverse.obj Y)).trans (by rw [hs]))
  have hcancel : C.tight.unitIso.hom.app (C.tight.inverse.obj (Q.obj Y)) ≫
      C.tight.inverse.map εQ = 𝟙 (C.tight.inverse.obj (Q.obj Y)) := by
    rw [hu, hmap] at htri
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at htri
    simpa [Category.assoc] using congrArg (eqToHom hs.symm ≫ · ≫ eqToHom hs) htri
  have heq : εQ = C.tight.counitIso.hom.app (Q.obj Y) := by
    apply C.tight.inverse.map_injective
    apply (cancel_epi (C.tight.unitIso.hom.app (C.tight.inverse.obj (Q.obj Y)))).mp
    exact hcancel.trans (C.tight.unit_inverse_comp (Q.obj Y)).symm
  exact (conj_eqToHom_iff_heq' _ _ hdom rfl).mp (by dsimp only [εQ] at heq; rw [← heq]; simp)

/-- Left frame compatibility of the loose-arrow counit with the tight counit. -/
theorem counitIso_hom_left {F : D ⟶ E} (C : CompatibleEquivalences F) (Y : LooseArrow E) :
    (C.looseArrow.counitIso.hom.app Y).left ≍ C.tight.counitIso.hom.app Y.src :=
  C.counitIso_hom_proj (PseudoDoubleCategory.src D) (PseudoDoubleCategory.src E)
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src C.inverse_src C.unitIso_hom_left Y

/-- Right frame compatibility of the loose-arrow counit with the tight counit. -/
theorem counitIso_hom_right {F : D ⟶ E} (C : CompatibleEquivalences F) (Y : LooseArrow E) :
    (C.looseArrow.counitIso.hom.app Y).right ≍ C.tight.counitIso.hom.app Y.tgt :=
  C.counitIso_hom_proj (PseudoDoubleCategory.tgt D) (PseudoDoubleCategory.tgt E)
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt C.inverse_tgt C.unitIso_hom_right Y

private theorem unitIso_inv_proj {F : D ⟶ E} (C : CompatibleEquivalences F)
    (P : LooseArrow D ⥤ D) (Q : LooseArrow E ⥤ E)
    (hF : F.toPrelaxDoubleFunctor.mapLooseArrow ⋙ Q = P ⋙ F.toFunctor)
    (hinv : C.looseArrow.inverse ⋙ P = Q ⋙ C.tight.inverse)
    (hunit : ∀ X : LooseArrow D,
      P.map (C.looseArrow.unitIso.hom.app X) ≍ C.tight.unitIso.hom.app (P.obj X))
    (X : LooseArrow D) :
    P.map (C.looseArrow.unitIso.inv.app X) ≍ C.tight.unitIso.inv.app (P.obj X) := by
  have hy : P.obj (C.looseArrow.inverse.obj (C.looseArrow.functor.obj X)) =
      C.tight.inverse.obj (C.tight.functor.obj (P.obj X)) :=
    (Functor.congr_obj hinv _).trans (congrArg C.tight.inverse.obj <|
      (Functor.congr_obj (congrArg (· ⋙ Q) C.looseArrow_functor) X).trans
        ((Functor.congr_obj hF X).trans (Functor.congr_obj C.tight_functor.symm (P.obj X))))
  have hhom : P.map (C.looseArrow.unitIso.hom.app X) ≫ eqToHom hy =
      C.tight.unitIso.hom.app (P.obj X) := by
    have h' := (conj_eqToHom_iff_heq' _ _ rfl hy.symm).mpr (hunit X)
    rw [h']
    simp
  have hinv' : eqToHom hy.symm ≫ P.map (C.looseArrow.unitIso.inv.app X) =
      C.tight.unitIso.inv.app (P.obj X) := by
    apply (cancel_epi (C.tight.unitIso.hom.app (P.obj X))).mp
    rw [C.tight.unitIso.hom_inv_id_app, ← hhom, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, ← P.map_comp, C.looseArrow.unitIso.hom_inv_id_app]
    simp
  exact (conj_eqToHom_iff_heq' _ _ hy rfl).mp (by simp [← hinv'])

private theorem counitIso_inv_proj {F : D ⟶ E} (C : CompatibleEquivalences F)
    (P : LooseArrow D ⥤ D) (Q : LooseArrow E ⥤ E)
    (hF : F.toPrelaxDoubleFunctor.mapLooseArrow ⋙ Q = P ⋙ F.toFunctor)
    (hinv : C.looseArrow.inverse ⋙ P = Q ⋙ C.tight.inverse)
    (hcounit : ∀ Y : LooseArrow E,
      Q.map (C.looseArrow.counitIso.hom.app Y) ≍ C.tight.counitIso.hom.app (Q.obj Y))
    (Y : LooseArrow E) :
    Q.map (C.looseArrow.counitIso.inv.app Y) ≍ C.tight.counitIso.inv.app (Q.obj Y) := by
  have hx : Q.obj (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)) =
      C.tight.functor.obj (C.tight.inverse.obj (Q.obj Y)) :=
    (Functor.congr_obj (congrArg (· ⋙ Q) C.looseArrow_functor) _).trans
      ((Functor.congr_obj hF _).trans ((congrArg F.obj (Functor.congr_obj hinv Y)).trans
        (Functor.congr_obj C.tight_functor.symm _)))
  have hhom : eqToHom hx.symm ≫ Q.map (C.looseArrow.counitIso.hom.app Y) =
      C.tight.counitIso.hom.app (Q.obj Y) := by
    have h' := (conj_eqToHom_iff_heq' _ _ hx rfl).mpr (hcounit Y)
    simp [h']
  have hinv' : Q.map (C.looseArrow.counitIso.inv.app Y) ≫ eqToHom hx =
      C.tight.counitIso.inv.app (Q.obj Y) := by
    apply (cancel_epi (C.tight.counitIso.hom.app (Q.obj Y))).mp
    rw [C.tight.counitIso.hom_inv_id_app, ← hhom, Category.assoc, ← Category.assoc _ _ (eqToHom hx),
      ← Q.map_comp, C.looseArrow.counitIso.hom_inv_id_app]
    simp
  exact (conj_eqToHom_iff_heq' _ _ rfl hx.symm).mp (by simp [← hinv', Category.assoc])

/-- Left frame compatibility of the inverse of the loose-arrow unit with the inverse of the tight
unit. -/
theorem unitIso_inv_left {F : D ⟶ E} (C : CompatibleEquivalences F) (X : LooseArrow D) :
    (C.looseArrow.unitIso.inv.app X).left ≍ C.tight.unitIso.inv.app X.src :=
  C.unitIso_inv_proj (PseudoDoubleCategory.src D) (PseudoDoubleCategory.src E)
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src C.inverse_src C.unitIso_hom_left X

/-- Right frame compatibility of the inverse of the loose-arrow unit with the inverse of the
tight unit. -/
theorem unitIso_inv_right {F : D ⟶ E} (C : CompatibleEquivalences F) (X : LooseArrow D) :
    (C.looseArrow.unitIso.inv.app X).right ≍ C.tight.unitIso.inv.app X.tgt :=
  C.unitIso_inv_proj (PseudoDoubleCategory.tgt D) (PseudoDoubleCategory.tgt E)
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt C.inverse_tgt C.unitIso_hom_right X

/-- Left frame compatibility of the inverse of the loose-arrow counit with the inverse of the
tight counit. -/
theorem counitIso_inv_left {F : D ⟶ E} (C : CompatibleEquivalences F) (Y : LooseArrow E) :
    (C.looseArrow.counitIso.inv.app Y).left ≍ C.tight.counitIso.inv.app Y.src :=
  C.counitIso_inv_proj (PseudoDoubleCategory.src D) (PseudoDoubleCategory.src E)
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src C.inverse_src C.counitIso_hom_left Y

/-- Right frame compatibility of the inverse of the loose-arrow counit with the inverse of the
tight counit. -/
theorem counitIso_inv_right {F : D ⟶ E} (C : CompatibleEquivalences F) (Y : LooseArrow E) :
    (C.looseArrow.counitIso.inv.app Y).right ≍ C.tight.counitIso.inv.app Y.tgt :=
  C.counitIso_inv_proj (PseudoDoubleCategory.tgt D) (PseudoDoubleCategory.tgt E)
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt C.inverse_tgt C.counitIso_hom_right Y

private theorem unitIso_hom_proj_of_counit {F : D ⟶ E}
    (tight : CategoryTheory.Equivalence D E)
    (looseArrow : CategoryTheory.Equivalence (LooseArrow D) (LooseArrow E))
    (htight : tight.functor = F.toFunctor)
    (hloose : looseArrow.functor = F.toPrelaxDoubleFunctor.mapLooseArrow)
    (P : LooseArrow D ⥤ D) (Q : LooseArrow E ⥤ E)
    (hF : F.toPrelaxDoubleFunctor.mapLooseArrow ⋙ Q = P ⋙ F.toFunctor)
    (hinv : looseArrow.inverse ⋙ P = Q ⋙ tight.inverse)
    (hcounit : ∀ Y : LooseArrow E,
      Q.map (looseArrow.counitIso.hom.app Y) ≍ tight.counitIso.hom.app (Q.obj Y))
    (X : LooseArrow D) :
    P.map (looseArrow.unitIso.hom.app X) ≍ tight.unitIso.hom.app (P.obj X) := by
  have hL : looseArrow.functor ⋙ Q = P ⋙ tight.functor := by rw [hloose, htight, hF]
  have hcod : P.obj (looseArrow.inverse.obj (looseArrow.functor.obj X)) =
      tight.inverse.obj (tight.functor.obj (P.obj X)) :=
    (Functor.congr_obj hinv _).trans (congrArg tight.inverse.obj (Functor.congr_obj hL X))
  let ηP : P.obj X ⟶ tight.inverse.obj (tight.functor.obj (P.obj X)) :=
    P.map (looseArrow.unitIso.hom.app X) ≫ eqToHom hcod
  have htri : Q.map (looseArrow.functor.map (looseArrow.unitIso.hom.app X)) ≫
      Q.map (looseArrow.counitIso.hom.app (looseArrow.functor.obj X)) =
      𝟙 (Q.obj (looseArrow.functor.obj X)) := by simp [← Q.map_comp]
  have hcod' : Q.obj (looseArrow.functor.obj (looseArrow.inverse.obj (looseArrow.functor.obj X))) =
      tight.functor.obj (tight.inverse.obj (tight.functor.obj (P.obj X))) :=
    (Functor.congr_obj hL _).trans (congrArg tight.functor.obj hcod)
  have hmap : Q.map (looseArrow.functor.map (looseArrow.unitIso.hom.app X)) =
      eqToHom (Functor.congr_obj hL X) ≫ tight.functor.map ηP ≫ eqToHom hcod'.symm := by
    have hnat := Functor.congr_hom hL (looseArrow.unitIso.hom.app X)
    rw [Functor.comp_map, Functor.comp_map] at hnat
    rw [hnat, tight.functor.map_comp, eqToHom_map]; simp [Category.assoc]
  have hc : Q.map (looseArrow.counitIso.hom.app (looseArrow.functor.obj X)) =
      eqToHom hcod' ≫ tight.counitIso.hom.app (tight.functor.obj (P.obj X)) ≫
        eqToHom (Functor.congr_obj hL X).symm :=
    (conj_eqToHom_iff_heq' _ _ hcod' (Functor.congr_obj hL X).symm).mpr
      ((hcounit (looseArrow.functor.obj X)).trans (by
        rw [show Q.obj (looseArrow.functor.obj X) = tight.functor.obj (P.obj X) from
          Functor.congr_obj hL X]))
  have hcancel : tight.functor.map ηP ≫ tight.counitIso.hom.app (tight.functor.obj (P.obj X)) =
      𝟙 (tight.functor.obj (P.obj X)) := by
    rw [hmap, hc] at htri
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at htri
    simpa [Category.assoc] using
      congrArg (eqToHom (Functor.congr_obj hL X).symm ≫ · ≫ eqToHom (Functor.congr_obj hL X)) htri
  have heq : ηP = tight.unitIso.hom.app (P.obj X) := tight.functor.map_injective <|
    (cancel_mono (tight.counitIso.hom.app (tight.functor.obj (P.obj X)))).mp
      (hcancel.trans (tight.functor_unitIso_comp (P.obj X)).symm)
  exact (conj_eqToHom_iff_heq' _ _ rfl hcod.symm).mp (by rw [← heq]; simp [ηP])

/-- Dual constructor for `CompatibleEquivalences`, specifying counit frame compatibility instead
of unit frame compatibility. -/
def ofCounit {F : D ⟶ E} (tight : CategoryTheory.Equivalence D E)
    (looseArrow : CategoryTheory.Equivalence (LooseArrow D) (LooseArrow E))
    (tight_functor : tight.functor = F.toFunctor)
    (looseArrow_functor : looseArrow.functor = F.toPrelaxDoubleFunctor.mapLooseArrow)
    (inverse_src :
      looseArrow.inverse ⋙ PseudoDoubleCategory.src D =
        PseudoDoubleCategory.src E ⋙ tight.inverse)
    (inverse_tgt :
      looseArrow.inverse ⋙ PseudoDoubleCategory.tgt D =
        PseudoDoubleCategory.tgt E ⋙ tight.inverse)
    (hcounit_left : ∀ Y : LooseArrow E,
      (looseArrow.counitIso.hom.app Y).left ≍ tight.counitIso.hom.app Y.src)
    (hcounit_right : ∀ Y : LooseArrow E,
      (looseArrow.counitIso.hom.app Y).right ≍ tight.counitIso.hom.app Y.tgt) :
    CompatibleEquivalences F where
  tight := tight
  looseArrow := looseArrow
  tight_functor := tight_functor
  looseArrow_functor := looseArrow_functor
  inverse_src := inverse_src
  inverse_tgt := inverse_tgt
  unitIso_hom_left := unitIso_hom_proj_of_counit tight looseArrow tight_functor looseArrow_functor
    (PseudoDoubleCategory.src D) (PseudoDoubleCategory.src E)
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src inverse_src hcounit_left
  unitIso_hom_right := unitIso_hom_proj_of_counit tight looseArrow tight_functor looseArrow_functor
    (PseudoDoubleCategory.tgt D) (PseudoDoubleCategory.tgt E)
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt inverse_tgt hcounit_right

private theorem symmPrelaxAdj_unit_app_proj {F : D ⟶ E} (C : CompatibleEquivalences F)
    (P : LooseArrow D ⥤ D) (Q : LooseArrow E ⥤ E)
    (hF : F.toPrelaxDoubleFunctor.mapLooseArrow ⋙ Q = P ⋙ F.toFunctor)
    (hinv : C.looseArrow.inverse ⋙ P = Q ⋙ C.tight.inverse)
    (hcounit : ∀ Y : LooseArrow E,
      Q.map (C.looseArrow.counitIso.inv.app Y) ≍ C.tight.counitIso.inv.app (Q.obj Y))
    (Y : LooseArrow E) :
    Q.map ((C.looseArrow.symm.toAdjunction.ofNatIsoRight
        (eqToIso C.looseArrow_functor)).unit.app Y) ≍
      (C.tight.symm.toAdjunction.ofNatIsoRight (eqToIso C.tight_functor)).unit.app (Q.obj Y) := by
  simp only [CategoryTheory.Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
    Functor.whiskerLeft_app, CategoryTheory.Equivalence.toAdjunction_unit,
    CategoryTheory.Equivalence.symm_unit, Q.map_comp, eqToIso.hom]
  have hx : Q.obj (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)) =
      C.tight.functor.obj (C.tight.inverse.obj (Q.obj Y)) :=
    (Functor.congr_obj (congrArg (· ⋙ Q) C.looseArrow_functor) _).trans
      ((Functor.congr_obj hF _).trans ((congrArg F.obj (Functor.congr_obj hinv Y)).trans
        (Functor.congr_obj C.tight_functor.symm _)))
  have hc : Q.map (C.looseArrow.counitIso.inv.app Y) ≫ eqToHom hx =
      C.tight.counitIso.inv.app (Q.obj Y) := by
    have h' := (conj_eqToHom_iff_heq' _ _ rfl hx.symm).mpr (hcounit Y)
    simp [h']
  have hcod : Q.obj (F.toPrelaxDoubleFunctor.mapLooseArrow.obj (C.looseArrow.inverse.obj Y)) =
      F.obj (C.tight.inverse.obj (Q.obj Y)) :=
    (Functor.congr_obj hF _).trans (congrArg F.obj (Functor.congr_obj hinv Y))
  refine (conj_eqToHom_iff_heq' _ _ rfl hcod.symm).mp ?_
  simp only [eqToHom_app, eqToHom_map]
  rw [← hc]
  simp [Category.assoc]

/-- The prelax adjunction `C.tight.inverse ⊣ F.toFunctor` /
`C.looseArrow.inverse ⊣ F.mapLooseArrow` induced by compatible equivalences for `F`. -/
def symmPrelaxAdj {F : D ⟶ E} (C : CompatibleEquivalences F) :
    PrelaxAdjunction
      (PrelaxDoubleFunctor.ofLooseArrow C.tight.inverse C.looseArrow.inverse
        C.inverse_src C.inverse_tgt)
      F.toLax.toPrelaxDoubleFunctor :=
  PrelaxAdjunction.ofLooseArrowLeft F.toLax.toPrelaxDoubleFunctor C.tight.inverse
    C.looseArrow.inverse C.inverse_src C.inverse_tgt
    (C.tight.symm.toAdjunction.ofNatIsoRight (eqToIso C.tight_functor))
    (C.looseArrow.symm.toAdjunction.ofNatIsoRight (eqToIso C.looseArrow_functor))
    (fun Y => (C.symmPrelaxAdj_unit_app_proj (PseudoDoubleCategory.src D)
      (PseudoDoubleCategory.src E) F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src
      C.inverse_src C.counitIso_inv_left Y : _))
    (fun Y => (C.symmPrelaxAdj_unit_app_proj (PseudoDoubleCategory.tgt D)
      (PseudoDoubleCategory.tgt E) F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt
      C.inverse_tgt C.counitIso_inv_right Y : _))

@[simp]
theorem symmPrelaxAdj_adj₀ {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.symmPrelaxAdj.adj₀ =
      C.tight.symm.toAdjunction.ofNatIsoRight (eqToIso C.tight_functor) :=
  PrelaxAdjunction.ofLooseArrowLeft_adj₀ _ _ _ _ _ _ _ _ _

@[simp]
theorem symmPrelaxAdj_adj₁ {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.symmPrelaxAdj.adj₁ =
      (C.looseArrow.symm.toAdjunction.ofNatIsoRight (eqToIso C.looseArrow_functor)).ofNatIsoLeft
        (eqToIso (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow C.tight.inverse
          C.looseArrow.inverse C.inverse_src C.inverse_tgt).symm) :=
  PrelaxAdjunction.ofLooseArrowLeft_adj₁ _ _ _ _ _ _ _ _ _

/-- Supplies invertibility of the unit of `C.symmPrelaxAdj.adj₁` for
`adjunctionOfLaxRightAdjoint`. -/
instance symmPrelaxAdj_isIso_adj₁_unit {F : D ⟶ E} (C : CompatibleEquivalences F) :
    IsIso C.symmPrelaxAdj.adj₁.unit := by
  rw [symmPrelaxAdj_adj₁, CategoryTheory.Adjunction.ofNatIsoLeft_unit,
    CategoryTheory.Adjunction.ofNatIsoRight_unit, CategoryTheory.Equivalence.toAdjunction_unit,
    CategoryTheory.Equivalence.symm_unit]
  have happ : ∀ X : LooseArrow E.Obj, IsIso
      (((C.looseArrow.counitInv ≫ C.looseArrow.symm.functor.whiskerLeft
          (eqToIso C.looseArrow_functor).hom) ≫
        Functor.whiskerRight (eqToIso (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow
          C.tight.inverse C.looseArrow.inverse C.inverse_src C.inverse_tgt).symm).hom
          F.toPrelaxDoubleFunctor.mapLooseArrow).app X) := by
    intro X
    have : IsIso (C.looseArrow.counitInv.app X) :=
      inferInstanceAs (IsIso (C.looseArrow.counitIso.inv.app X))
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, eqToIso.hom]
    infer_instance
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ happ

/-- Supplies invertibility of the counit of `C.symmPrelaxAdj.adj₁` for
`adjunctionOfLaxRightAdjoint`. -/
instance symmPrelaxAdj_isIso_adj₁_counit {F : D ⟶ E} (C : CompatibleEquivalences F) :
    IsIso C.symmPrelaxAdj.adj₁.counit := by
  rw [symmPrelaxAdj_adj₁, CategoryTheory.Adjunction.ofNatIsoLeft_counit,
    CategoryTheory.Adjunction.ofNatIsoRight_counit,
    CategoryTheory.Equivalence.toAdjunction_counit, CategoryTheory.Equivalence.symm_counit]
  have happ : ∀ X : LooseArrow D.Obj, IsIso
      ((F.toPrelaxDoubleFunctor.mapLooseArrow.whiskerLeft
          (eqToIso (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow
            C.tight.inverse C.looseArrow.inverse C.inverse_src C.inverse_tgt).symm).inv ≫
        Functor.whiskerRight (eqToIso C.looseArrow_functor).inv C.looseArrow.symm.functor ≫
          C.looseArrow.unitInv).app X) := by
    intro X
    have : IsIso (C.looseArrow.unitInv.app X) :=
      inferInstanceAs (IsIso (C.looseArrow.unitIso.inv.app X))
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, eqToIso.inv]
    infer_instance
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ happ

/-- Supplies invertibility of the unit inverse-mate transformation for `pseudoInverse` and
`symmAdj`. -/
instance symmPrelaxAdj_isIso_unit_mate {F : D ⟶ E} (C : CompatibleEquivalences F) :
    IsIso ((mateEquiv C.symmPrelaxAdj.adj₀ C.symmPrelaxAdj.adj₁).symm F.toLax.mapUnitNatTrans) :=
  isIso_mateEquiv_symm_mapUnitNatTrans_of_isIso_adj₁_unit F.toLax C.symmPrelaxAdj

/-- Supplies invertibility of the composition inverse-mate transformation for `pseudoInverse` and
`symmAdj`. -/
instance symmPrelaxAdj_isIso_comp_mate {F : D ⟶ E} (C : CompatibleEquivalences F) :
    IsIso ((mateEquiv C.symmPrelaxAdj.adjPair C.symmPrelaxAdj.adj₁).symm
      F.toLax.mapCompNatTrans) :=
  isIso_mateEquiv_symm_mapCompNatTrans F.toLax C.symmPrelaxAdj

/-- The pseudo double inverse constructed from compatible equivalences for `F : D ⟶ E`. -/
noncomputable def pseudoInverse {F : D ⟶ E} (C : CompatibleEquivalences F) : E ⟶ D :=
  PseudoDoubleFunctor.ofLaxRightAdjoint F.toLax C.symmPrelaxAdj

/-- The underlying tight functor of `C.pseudoInverse` is `C.tight.inverse`. -/
@[simp]
theorem pseudoInverse_toFunctor {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.pseudoInverse.toFunctor = C.tight.inverse := by
  dsimp only [pseudoInverse]
  rw [PseudoDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor,
    PrelaxDoubleFunctor.ofLooseArrow_toFunctor]

/-- The underlying loose-arrow functor of `C.pseudoInverse` is `C.looseArrow.inverse`. -/
@[simp]
theorem pseudoInverse_mapLooseArrow {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.pseudoInverse.toPrelaxDoubleFunctor.mapLooseArrow = C.looseArrow.inverse := by
  dsimp only [pseudoInverse]
  rw [PseudoDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor,
    PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow]

/-- The adjunction `C.pseudoInverse ⊣ F` in `DblCat`. -/
noncomputable def symmAdj {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Bicategory.Adjunction C.pseudoInverse F :=
  adjunctionOfLaxRightAdjoint F C.symmPrelaxAdj
    (hUnit := C.symmPrelaxAdj_isIso_unit_mate) (hComp := C.symmPrelaxAdj_isIso_comp_mate)

/-- The loose-arrow functor of `C.pseudoInverse` is an equivalence of categories (it is
`C.looseArrow.inverse`). -/
noncomputable instance isEquivalence_pseudoInverse_mapLooseArrow {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.pseudoInverse.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
  rw [C.pseudoInverse_mapLooseArrow]
  infer_instance

/-- Reconstruct an equivalence `Bicategory.Equivalence D E` in `DblCat` from compatible
equivalences for `F`. -/
noncomputable def toEquivalence {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Bicategory.Equivalence D E :=
  (@Bicategory.Adjunction.toDoubleEquivalence _ _ _ _ C.symmAdj
    C.isEquivalence_pseudoInverse_mapLooseArrow).symm

@[simp]
theorem toEquivalence_hom {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toEquivalence.hom = F :=
  (rfl)

@[simp]
theorem toEquivalence_inv {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toEquivalence.inv = C.pseudoInverse :=
  (rfl)

private theorem inv_heq_of_hom_comp_eq_id {𝒞 : Type*} [Category 𝒞]
    {X₁ X₂ Y₁ Y₂ : 𝒞} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (hf : HEq f₁ f₂) [IsIso f₁]
    {g : Y₂ ⟶ X₂} (hfg : f₂ ≫ g = 𝟙 X₂) :
    HEq (CategoryTheory.inv f₁) g := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  exact heq_of_eq (IsIso.inv_eq_of_hom_inv_id hfg)

private theorem map₂_inv_toNatTrans_heq
    (Φ : PrelaxFunctor DblCat.{u, v, w, x} Cat.{v', u'})
    {X Y : DblCat.{u, v, w, x}} {a b a' b' : X ⟶ Y}
    (ha : a = a') (hb : b = b') (c : a ≅ b) (τ : a' ⟶ b') (hτ : HEq c.hom τ)
    {F₁ F₂ : Φ.obj X ⥤ Φ.obj Y}
    (hF₁ : (Φ.map a').toFunctor = F₁) (hF₂ : (Φ.map b').toFunctor = F₂)
    {f : F₁ ⟶ F₂} (hf : HEq (Φ.map₂ τ).toNatTrans f)
    {g : F₂ ⟶ F₁} (hfg : f ≫ g = 𝟙 F₁) :
    HEq (Φ.map₂ c.inv).toNatTrans g := by
  subst ha hb
  obtain rfl := eq_of_heq hτ
  have : IsIso (Φ.map₂ c.hom).toNatTrans :=
    inferInstanceAs (IsIso (Φ.map₂Iso c).hom.toNatTrans)
  have hinv : (Φ.map₂ c.inv).toNatTrans = CategoryTheory.inv (Φ.map₂ c.hom).toNatTrans :=
    (IsIso.inv_eq_of_hom_inv_id (Cat.Hom.hom_inv_id_toNatTrans (Φ.map₂Iso c))).symm
  rw [hinv]
  exact inv_heq_of_hom_comp_eq_id hF₁ hF₂ hf hfg

private theorem equivalence_ext_heq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (e₁ e₂ : 𝒞 ≌ 𝒟) (hf : e₁.functor = e₂.functor) (hi : e₁.inverse = e₂.inverse)
    (hu : HEq e₁.unitIso.hom e₂.unitIso.hom)
    (hc : HEq e₁.counitIso.hom e₂.counitIso.hom) : e₁ = e₂ := by
  rcases e₁ with ⟨f₁, g₁, u₁, c₁, t₁⟩
  rcases e₂ with ⟨f₂, g₂, u₂, c₂, t₂⟩
  dsimp only at hf hi
  subst hf hi
  obtain rfl := Iso.ext (eq_of_heq hu)
  obtain rfl := Iso.ext (eq_of_heq hc)
  rfl

private theorem adjunction_ofNatIsoRight_eqToIso_heq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L : 𝒞 ⥤ 𝒟} {R R' : 𝒟 ⥤ 𝒞} (adj : L ⊣ R) (hR : R = R') :
    HEq (adj.ofNatIsoRight (eqToIso hR)) adj := by
  subst hR
  apply heq_of_eq
  apply CategoryTheory.Adjunction.ext
  simp

private theorem adjunction_ofNatIsoLeft_eqToIso_heq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L L' : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R) (hL : L = L') :
    HEq (adj.ofNatIsoLeft (eqToIso hL)) adj := by
  subst hL
  apply heq_of_eq
  apply CategoryTheory.Adjunction.ext
  simp

private theorem adjunction_unit_heq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L₁ L₂ : 𝒞 ⥤ 𝒟} {R₁ R₂ : 𝒟 ⥤ 𝒞} (hL : L₁ = L₂) (hR : R₁ = R₂)
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} (hadj : HEq adj₁ adj₂) :
    HEq adj₁.unit adj₂.unit := by
  subst hL hR
  obtain rfl := eq_of_heq hadj
  rfl

private theorem adjunction_counit_heq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L₁ L₂ : 𝒞 ⥤ 𝒟} {R₁ R₂ : 𝒟 ⥤ 𝒞} (hL : L₁ = L₂) (hR : R₁ = R₂)
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} (hadj : HEq adj₁ adj₂) :
    HEq adj₁.counit adj₂.counit := by
  subst hL hR
  obtain rfl := eq_of_heq hadj
  rfl

private theorem adjunction_ext_heq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L₁ L₂ : 𝒞 ⥤ 𝒟} {R₁ R₂ : 𝒟 ⥤ 𝒞} (hL : L₁ = L₂) (hR : R₁ = R₂)
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} (hunit : HEq adj₁.unit adj₂.unit) :
    HEq adj₁ adj₂ := by
  subst hL hR
  exact heq_of_eq (CategoryTheory.Adjunction.ext (eq_of_heq hunit))

private theorem symmAdj_toTight_heq {F : D ⟶ E} (C : CompatibleEquivalences F) :
    HEq C.symmAdj.toTight C.tight.symm.toAdjunction := by
  rw [symmAdj]
  refine (@toTight_adjunctionOfLaxRightAdjoint _ _ _ F C.symmPrelaxAdj
    C.symmPrelaxAdj_isIso_unit_mate C.symmPrelaxAdj_isIso_comp_mate).trans ?_
  rw [C.symmPrelaxAdj_adj₀]
  exact adjunction_ofNatIsoRight_eqToIso_heq _ C.tight_functor

private theorem symmAdj_toLooseArrow_heq {F : D ⟶ E} (C : CompatibleEquivalences F) :
    HEq C.symmAdj.toLooseArrow C.looseArrow.symm.toAdjunction := by
  rw [symmAdj]
  refine (@toLooseArrow_adjunctionOfLaxRightAdjoint _ _ _ F C.symmPrelaxAdj
    C.symmPrelaxAdj_isIso_unit_mate C.symmPrelaxAdj_isIso_comp_mate).trans ?_
  rw [C.symmPrelaxAdj_adj₁]
  exact (adjunction_ofNatIsoLeft_eqToIso_heq _ _).trans
    (adjunction_ofNatIsoRight_eqToIso_heq _ C.looseArrow_functor)

private theorem equivalence_eq_of_strictPseudofunctor
    (Φ : StrictPseudofunctor DblCat.{u, v, w, x} Cat.{v', u'})
    {F : D ⟶ E} (C : CompatibleEquivalences F)
    (e₁ e₂ : CategoryTheory.Equivalence (Φ.obj D) (Φ.obj E))
    (hf₁ : e₁.functor = (Φ.map F).toFunctor)
    (hi₁ : e₁.inverse = (Φ.map C.pseudoInverse).toFunctor)
    (hu₁ : HEq e₁.unitIso.hom (Φ.map₂ C.symmAdj.toDoubleEquivalence.counit.inv).toNatTrans)
    (hc₁ : HEq e₁.counitIso.hom (Φ.map₂ C.symmAdj.toDoubleEquivalence.unit.inv).toNatTrans)
    (hf₂ : e₂.functor = (Φ.map F).toFunctor)
    (hi₂ : e₂.inverse = (Φ.map C.pseudoInverse).toFunctor)
    (hcou : HEq (Φ.map₂ C.symmAdj.counit).toNatTrans e₂.unitIso.inv)
    (hu : HEq (Φ.map₂ C.symmAdj.unit).toNatTrans e₂.counitIso.inv) :
    e₁ = e₂ := by
  have hdom₁ : (Φ.map (F ≫ C.pseudoInverse)).toFunctor = e₂.functor ⋙ e₂.inverse :=
    (congrArg Cat.Hom.toFunctor (Φ.map_comp F C.pseudoInverse)).trans
      ((Cat.Hom.comp_toFunctor _ _).trans (congrArg₂ (· ⋙ ·) hf₂.symm hi₂.symm))
  have hcod₁ : (Φ.map (𝟙 D)).toFunctor = 𝟭 (Φ.obj D) :=
    (congrArg Cat.Hom.toFunctor (Φ.map_id D)).trans Cat.Hom.id_toFunctor
  have hdom₂ : (Φ.map (𝟙 E)).toFunctor = 𝟭 (Φ.obj E) :=
    (congrArg Cat.Hom.toFunctor (Φ.map_id E)).trans Cat.Hom.id_toFunctor
  have hcod₂ : (Φ.map (C.pseudoInverse ≫ F)).toFunctor = e₂.inverse ⋙ e₂.functor :=
    (congrArg Cat.Hom.toFunctor (Φ.map_comp C.pseudoInverse F)).trans
      ((Cat.Hom.comp_toFunctor _ _).trans (congrArg₂ (· ⋙ ·) hi₂.symm hf₂.symm))
  have hunit : HEq e₁.unitIso.hom e₂.unitIso.hom := hu₁.trans <|
    map₂_inv_toNatTrans_heq Φ.toPrelaxFunctor
      (by rw [C.symmAdj.toDoubleEquivalence_hom, C.symmAdj.toDoubleEquivalence_inv]) rfl
      C.symmAdj.toDoubleEquivalence.counit C.symmAdj.counit
      (heq_of_eq C.symmAdj.toDoubleEquivalence_counit_hom) hdom₁ hcod₁ hcou
      e₂.unitIso.inv_hom_id
  have hcounit : HEq e₁.counitIso.hom e₂.counitIso.hom := hc₁.trans <|
    map₂_inv_toNatTrans_heq Φ.toPrelaxFunctor rfl
      (by rw [C.symmAdj.toDoubleEquivalence_hom, C.symmAdj.toDoubleEquivalence_inv])
      C.symmAdj.toDoubleEquivalence.unit C.symmAdj.unit
      (heq_of_eq C.symmAdj.toDoubleEquivalence_unit_hom) hdom₂ hcod₂ hu
      e₂.counitIso.inv_hom_id
  exact equivalence_ext_heq e₁ e₂ (hf₁.trans hf₂.symm) (hi₁.trans hi₂.symm) hunit hcounit

/-- The tight equivalence underlying `C.toEquivalence` recovers `C.tight`. -/
@[simp]
theorem toEquivalence_toTight {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toEquivalence.toTight = C.tight :=
  equivalence_eq_of_strictPseudofunctor DblCat.tight C C.toEquivalence.toTight C.tight
    (by rw [Bicategory.Equivalence.toTight_functor, C.toEquivalence_hom]; rfl)
    (by rw [Bicategory.Equivalence.toTight_inverse, C.toEquivalence_inv]; rfl)
    (heq_of_eq (by rw [Bicategory.Equivalence.toTight_unitIso_hom]; rfl))
    (heq_of_eq (by rw [Bicategory.Equivalence.toTight_counitIso_hom]; rfl))
    C.tight_functor C.pseudoInverse_toFunctor.symm
    ((heq_of_eq (Bicategory.Adjunction.toTight_counit C.symmAdj).symm).trans
      (adjunction_counit_heq C.pseudoInverse_toFunctor C.tight_functor.symm C.symmAdj_toTight_heq))
    ((heq_of_eq (Bicategory.Adjunction.toTight_unit C.symmAdj).symm).trans
      (adjunction_unit_heq C.pseudoInverse_toFunctor C.tight_functor.symm C.symmAdj_toTight_heq))

/-- The loose-arrow equivalence underlying `C.toEquivalence` recovers `C.looseArrow`. -/
@[simp]
theorem toEquivalence_toLooseArrow {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toEquivalence.toLooseArrow = C.looseArrow :=
  equivalence_eq_of_strictPseudofunctor DblCat.looseArrow C
    C.toEquivalence.toLooseArrow C.looseArrow
    (by rw [Bicategory.Equivalence.toLooseArrow_functor, C.toEquivalence_hom]; rfl)
    (by rw [Bicategory.Equivalence.toLooseArrow_inverse, C.toEquivalence_inv]; rfl)
    (heq_of_eq (by rw [Bicategory.Equivalence.toLooseArrow_unitIso_hom]; rfl))
    (heq_of_eq (by rw [Bicategory.Equivalence.toLooseArrow_counitIso_hom]; rfl))
    C.looseArrow_functor C.pseudoInverse_mapLooseArrow.symm
    ((heq_of_eq (Bicategory.Adjunction.toLooseArrow_counit C.symmAdj).symm).trans
      (adjunction_counit_heq C.pseudoInverse_mapLooseArrow C.looseArrow_functor.symm
        C.symmAdj_toLooseArrow_heq))
    ((heq_of_eq (Bicategory.Adjunction.toLooseArrow_unit C.symmAdj).symm).trans
      (adjunction_unit_heq C.pseudoInverse_mapLooseArrow C.looseArrow_functor.symm
        C.symmAdj_toLooseArrow_heq))

end CompatibleEquivalences

end TauCeti.DblCat

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

variable {D E : DblCat.{u, v, w, x}}

/-- Unpack a double equivalence `e : Bicategory.Equivalence D E` into compatible ordinary
equivalences on tight categories and categories of loose arrows. -/
noncomputable def toCompatibleEquivalences (e : Bicategory.Equivalence D E) :
    DblCat.CompatibleEquivalences e.hom where
  tight := e.toTight
  looseArrow := e.toLooseArrow
  tight_functor := (rfl)
  looseArrow_functor := (rfl)
  inverse_src := e.inv.toPrelaxDoubleFunctor.mapLooseArrow_comp_src
  inverse_tgt := e.inv.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt
  unitIso_hom_left X := heq_of_eq <| by
    have h := NatTrans.congr_app e.toLooseArrow_unitIso_hom_whiskerRight_src X
    dsimp only [Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
    exact h
  unitIso_hom_right X := heq_of_eq <| by
    have h := NatTrans.congr_app e.toLooseArrow_unitIso_hom_whiskerRight_tgt X
    dsimp only [Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
    exact h

@[simp]
theorem toCompatibleEquivalences_tight (e : Bicategory.Equivalence D E) :
    e.toCompatibleEquivalences.tight = e.toTight :=
  (rfl)

@[simp]
theorem toCompatibleEquivalences_looseArrow (e : Bicategory.Equivalence D E) :
    e.toCompatibleEquivalences.looseArrow = e.toLooseArrow :=
  (rfl)

private theorem equiv_symm_toAdjunction_heq
    (Φ : StrictPseudofunctor DblCat.{u, v, w, x} Cat.{v', u'})
    (e : Bicategory.Equivalence D E) (e₀ : CategoryTheory.Equivalence (Φ.obj D) (Φ.obj E))
    (adj₀ : (Φ.map e.symm.hom).toFunctor ⊣ (Φ.map e.symm.inv).toFunctor)
    (hinv : e₀.inverse = (Φ.map e.symm.hom).toFunctor)
    (hfun : e₀.functor = (Φ.map e.symm.inv).toFunctor)
    (hcounit_hom : HEq e₀.counitIso.hom (Φ.map₂ e.counit.hom).toNatTrans)
    (hadj_unit : HEq adj₀.unit (Φ.map₂ e.symm.adj.unit).toNatTrans) :
    HEq e₀.symm.toAdjunction adj₀ := by
  have hunit : HEq e₀.symm.toAdjunction.unit adj₀.unit := by
    have hdom : (Φ.map (e.inv ≫ e.hom)).toFunctor = e₀.inverse ⋙ e₀.functor :=
      (congrArg Cat.Hom.toFunctor (Φ.map_comp e.inv e.hom)).trans
        ((Cat.Hom.comp_toFunctor _ _).trans (congrArg₂ (· ⋙ ·) hinv.symm hfun.symm))
    have hcod : (Φ.map (𝟙 E)).toFunctor = 𝟭 (Φ.obj E) :=
      (congrArg Cat.Hom.toFunctor (Φ.map_id E)).trans Cat.Hom.id_toFunctor
    have hinv_counit : CategoryTheory.inv e₀.counitIso.hom = e₀.counitIso.inv :=
      IsIso.inv_eq_of_hom_inv_id e₀.counitIso.hom_inv_id
    have h1 : HEq e₀.counitIso.inv (Φ.map₂ e.counit.inv).toNatTrans :=
      (heq_of_eq hinv_counit.symm).trans <|
        DblCat.CompatibleEquivalences.inv_heq_of_hom_comp_eq_id hdom.symm hcod.symm
          hcounit_hom (Cat.Hom.hom_inv_id_toNatTrans (Φ.map₂Iso e.counit))
    have h2 : e.symm.adj.unit = e.counit.inv := by
      rw [Bicategory.Equivalence.adj_unit, Bicategory.Equivalence.symm_unit, Iso.symm_hom]
    exact h1.trans ((congr_arg_heq (fun τ => (Φ.map₂ τ).toNatTrans) h2.symm).trans hadj_unit.symm)
  exact DblCat.CompatibleEquivalences.adjunction_ext_heq hinv hfun hunit

private theorem toCompatibleEquivalences_symmPrelaxAdj_adj₀ (e : Bicategory.Equivalence D E) :
    e.toCompatibleEquivalences.symmPrelaxAdj.adj₀ ≍ e.symm.adj.toOplaxLax.adj₀ := by
  rw [DblCat.CompatibleEquivalences.symmPrelaxAdj_adj₀, Adjunction.toOplaxLax_adj₀]
  exact (DblCat.CompatibleEquivalences.adjunction_ofNatIsoRight_eqToIso_heq _ _).trans <|
    equiv_symm_toAdjunction_heq DblCat.tight e e.toTight e.symm.adj.toTight rfl rfl
      (heq_of_eq (by rw [Bicategory.Equivalence.toTight_counitIso_hom]; rfl))
      (heq_of_eq (by rw [Adjunction.toTight_unit]; rfl))

private theorem toCompatibleEquivalences_symmPrelaxAdj_adj₁ (e : Bicategory.Equivalence D E) :
    e.toCompatibleEquivalences.symmPrelaxAdj.adj₁ ≍ e.symm.adj.toOplaxLax.adj₁ := by
  rw [DblCat.CompatibleEquivalences.symmPrelaxAdj_adj₁, Adjunction.toOplaxLax_adj₁]
  refine (DblCat.CompatibleEquivalences.adjunction_ofNatIsoLeft_eqToIso_heq _ _).trans ?_
  refine (DblCat.CompatibleEquivalences.adjunction_ofNatIsoRight_eqToIso_heq _ _).trans ?_
  exact equiv_symm_toAdjunction_heq DblCat.looseArrow e e.toLooseArrow e.symm.adj.toLooseArrow
    rfl rfl
    (heq_of_eq (by rw [Bicategory.Equivalence.toLooseArrow_counitIso_hom]; rfl))
    (heq_of_eq (by rw [Adjunction.toLooseArrow_unit]; rfl))

private theorem toEquivalence_toCompatibleEquivalences_inv (e : Bicategory.Equivalence D E) :
    e.toCompatibleEquivalences.toEquivalence.inv = e.inv := by
  apply PseudoDoubleFunctor.ext_toOplax
  rw [DblCat.CompatibleEquivalences.toEquivalence_inv, DblCat.CompatibleEquivalences.pseudoInverse,
    PseudoDoubleFunctor.ofLaxRightAdjoint_toOplax]
  refine .trans ?_ (OplaxDoubleFunctor.eq_ofLaxRightAdjoint e.symm.adj.toOplaxLax).symm
  have key : ∀ {F' : D ⟶ E} (_ : e.hom = F')
      {G₁ : PrelaxDoubleFunctor E D} (_ : G₁ = e.symm.hom.toPrelaxDoubleFunctor)
      (A₁ : PrelaxAdjunction G₁ e.hom.toLax.toPrelaxDoubleFunctor)
      (A₂ : PrelaxAdjunction e.symm.hom.toPrelaxDoubleFunctor F'.toLax.toPrelaxDoubleFunctor),
      A₁.adj₀ ≍ A₂.adj₀ → A₁.adj₁ ≍ A₂.adj₁ →
      OplaxDoubleFunctor.ofLaxRightAdjoint e.hom.toLax A₁ =
        OplaxDoubleFunctor.ofLaxRightAdjoint F'.toLax A₂ := by
    intro F' rfl G₁ rfl A₁ A₂ h₀ h₁
    exact congrArg (OplaxDoubleFunctor.ofLaxRightAdjoint e.hom.toLax)
      (PrelaxAdjunction.ext (eq_of_heq h₀) (eq_of_heq h₁))
  exact key rfl (PrelaxDoubleFunctor.ofLooseArrow_self e.inv.toPrelaxDoubleFunctor)
    e.toCompatibleEquivalences.symmPrelaxAdj e.symm.adj.toOplaxLax.toPrelaxAdjunction
    (toCompatibleEquivalences_symmPrelaxAdj_adj₀ e)
    (toCompatibleEquivalences_symmPrelaxAdj_adj₁ e)

private theorem iso_heq_of_toLooseArrowNatTrans_heq
    {X : DblCat.{u, v, w, x}} {F₁ F₂ G₁ G₂ : X ⟶ X}
    (hF : F₁ = F₂) (hG : G₁ = G₂) (u₁ : F₁ ≅ G₁) (u₂ : F₂ ≅ G₂)
    (h : HEq u₁.hom.toPrelaxTightTrans.toLooseArrowNatTrans
      u₂.hom.toPrelaxTightTrans.toLooseArrowNatTrans) :
    HEq u₁ u₂ := by
  subst hF hG
  rw [heq_iff_eq]
  refine Iso.ext <| LaxTightTrans.ext_toPrelax <|
    (PrelaxTightTrans.mapLooseArrowFunctor X X).map_injective ?_
  dsimp only [PrelaxTightTrans.mapLooseArrowFunctor]
  exact eq_of_heq h

/-- Reconstructing a double equivalence from its unpacked compatible equivalences recovers the
original double equivalence. -/
@[simp]
theorem toEquivalence_toCompatibleEquivalences (e : Bicategory.Equivalence D E) :
    e.toCompatibleEquivalences.toEquivalence = e := by
  let C := e.toCompatibleEquivalences
  have hinv : C.toEquivalence.inv = e.inv := toEquivalence_toCompatibleEquivalences_inv e
  have hunit : HEq C.toEquivalence.unit e.unit :=
    iso_heq_of_toLooseArrowNatTrans_heq
      rfl (by rw [C.toEquivalence_hom, hinv])
      C.toEquivalence.unit e.unit
      ((heq_of_eq C.toEquivalence.toLooseArrow_unitIso_hom.symm).trans
        ((congr_arg_heq (fun eqv : LooseArrow D ≌ LooseArrow E => eqv.unitIso.hom)
          C.toEquivalence_toLooseArrow).trans
          (heq_of_eq e.toLooseArrow_unitIso_hom)))
  have hcounit : HEq C.toEquivalence.counit e.counit :=
    iso_heq_of_toLooseArrowNatTrans_heq
      (by rw [hinv, C.toEquivalence_hom]) rfl
      C.toEquivalence.counit e.counit
      ((heq_of_eq C.toEquivalence.toLooseArrow_counitIso_hom.symm).trans
        ((congr_arg_heq (fun eqv : LooseArrow D ≌ LooseArrow E => eqv.counitIso.hom)
          C.toEquivalence_toLooseArrow).trans
          (heq_of_eq e.toLooseArrow_counitIso_hom)))
  exact Bicategory.Equivalence.ext C.toEquivalence_hom hinv hunit hcounit

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}}

private theorem CompatibleEquivalences.hext {F₁ F₂ : D ⟶ E} (hF : F₁ = F₂)
    {C₁ : CompatibleEquivalences F₁} {C₂ : CompatibleEquivalences F₂}
    (ht : C₁.tight = C₂.tight) (hl : C₁.looseArrow = C₂.looseArrow) : HEq C₁ C₂ := by
  subst hF
  exact heq_of_eq (CompatibleEquivalences.ext ht hl)

/-- Unpacking a reconstructed double equivalence recovers the original compatible equivalences. -/
@[simp]
theorem CompatibleEquivalences.toCompatibleEquivalences_toEquivalence {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.toEquivalence_hom ▸ C.toEquivalence.toCompatibleEquivalences = C :=
  eq_of_heq ((eqRec_heq C.toEquivalence_hom C.toEquivalence.toCompatibleEquivalences).trans
    (CompatibleEquivalences.hext C.toEquivalence_hom
      C.toEquivalence_toTight C.toEquivalence_toLooseArrow))

/-- Specified equivalences in `DblCat` with forward functor `F` are equivalent to compatible
ordinary equivalences on tight categories and categories of loose arrows
(Shulman [Sh, Theorem 7.8]). -/
noncomputable def compatibleEquivalencesEquiv (F : D ⟶ E) :
    { e : Bicategory.Equivalence D E // e.hom = F } ≃ CompatibleEquivalences F where
  toFun e := e.property ▸ e.val.toCompatibleEquivalences
  invFun C := ⟨C.toEquivalence, C.toEquivalence_hom⟩
  left_inv e := by
    rcases e with ⟨e, rfl⟩
    exact Subtype.ext e.toEquivalence_toCompatibleEquivalences
  right_inv C := C.toCompatibleEquivalences_toEquivalence

@[simp]
theorem compatibleEquivalencesEquiv_apply (F : D ⟶ E)
    (e : { e : Bicategory.Equivalence D E // e.hom = F }) :
    compatibleEquivalencesEquiv F e = e.property ▸ e.val.toCompatibleEquivalences :=
  (rfl)

@[simp]
theorem compatibleEquivalencesEquiv_symm_apply {F : D ⟶ E} (C : CompatibleEquivalences F) :
    (compatibleEquivalencesEquiv F).symm C = ⟨C.toEquivalence, C.toEquivalence_hom⟩ :=
  (rfl)

/-- A pseudo double functor `F : D ⟶ E` is the forward part of an equivalence in `DblCat` iff it
admits compatible ordinary equivalences on tight categories and categories of loose arrows
(Shulman [Sh, Theorem 7.8]). -/
theorem exists_equivalence_hom_eq_iff_nonempty_compatibleEquivalences (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔ Nonempty (CompatibleEquivalences F) :=
  ⟨fun ⟨e, he⟩ => ⟨he ▸ e.toCompatibleEquivalences⟩,
    fun ⟨C⟩ => ⟨C.toEquivalence, C.toEquivalence_hom⟩⟩

end TauCeti.DblCat
