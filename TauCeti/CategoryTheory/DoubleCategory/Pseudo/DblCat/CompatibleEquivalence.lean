/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Doctrinal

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

universe u v w x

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

instance symmPrelaxAdj_isIso_unit_mate {F : D ⟶ E} (C : CompatibleEquivalences F) :
    IsIso ((mateEquiv C.symmPrelaxAdj.adj₀ C.symmPrelaxAdj.adj₁).symm F.toLax.mapUnitNatTrans) :=
  isIso_mateEquiv_symm_mapUnitNatTrans_of_isIso_adj₁_unit F.toLax C.symmPrelaxAdj

instance symmPrelaxAdj_isIso_comp_mate {F : D ⟶ E} (C : CompatibleEquivalences F) :
    IsIso ((mateEquiv C.symmPrelaxAdj.adjPair C.symmPrelaxAdj.adj₁).symm
      F.toLax.mapCompNatTrans) :=
  isIso_mateEquiv_symm_mapCompNatTrans F.toLax C.symmPrelaxAdj

/-- The pseudo double inverse constructed from compatible equivalences for `F : D ⟶ E`. -/
-- Exposed so downstream callers and round-trip proofs see the underlying doctrinal construction.
@[expose] noncomputable def pseudoInverse {F : D ⟶ E} (C : CompatibleEquivalences F) : E ⟶ D :=
  PseudoDoubleFunctor.ofLaxRightAdjoint F.toLax C.symmPrelaxAdj

/-- The adjunction `C.pseudoInverse ⊣ F` in `DblCat`. -/
noncomputable def symmAdj {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Bicategory.Adjunction C.pseudoInverse F :=
  adjunctionOfLaxRightAdjoint F C.symmPrelaxAdj
    (hUnit := C.symmPrelaxAdj_isIso_unit_mate) (hComp := C.symmPrelaxAdj_isIso_comp_mate)

/-- The pseudo double inverse constructed from compatible equivalences preserves equivalences
on loose arrows. -/
noncomputable instance isEquivalence_pseudoInverse_mapLooseArrow {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.pseudoInverse.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
  have h : C.pseudoInverse.toPrelaxDoubleFunctor.mapLooseArrow = C.looseArrow.inverse := by
    dsimp only [pseudoInverse]
    rw [PseudoDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor,
      PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow]
  rw [h]
  infer_instance

/-- Reconstruct a double equivalence `D ≌ E` in `DblCat` from compatible equivalences for `F`. -/
-- Exposed so the forward and inverse functors compute in `toEquivalence_hom` and
-- `toEquivalence_inv`.
@[expose] noncomputable def toEquivalence {F : D ⟶ E} (C : CompatibleEquivalences F) :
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

private theorem tight_map₂_inv {X Y : DblCat.{u, v, w, x}} {a b : X ⟶ Y} (c : a ≅ b) :
    ∃ _ : IsIso (DblCat.tight.map₂ c.hom).toNatTrans,
      (DblCat.tight.map₂ c.inv).toNatTrans =
        CategoryTheory.inv (DblCat.tight.map₂ c.hom).toNatTrans := by
  have h1 := congrArg (fun τ => (DblCat.tight.map₂ τ).toNatTrans) c.hom_inv_id
  have h2 := congrArg (fun τ => (DblCat.tight.map₂ τ).toNatTrans) c.inv_hom_id
  rw [DblCat.tight.map₂_comp, DblCat.tight.map₂_id] at h1 h2
  have : IsIso (DblCat.tight.map₂ c.hom).toNatTrans :=
    ⟨⟨(DblCat.tight.map₂ c.inv).toNatTrans, h1, h2⟩⟩
  exact ⟨this, (cancel_epi (DblCat.tight.map₂ c.hom).toNatTrans).mp
    (h1.trans (IsIso.hom_inv_id _).symm)⟩

private theorem looseArrow_map₂_inv {X Y : DblCat.{u, v, w, x}} {a b : X ⟶ Y} (c : a ≅ b) :
    ∃ _ : IsIso (DblCat.looseArrow.map₂ c.hom).toNatTrans,
      (DblCat.looseArrow.map₂ c.inv).toNatTrans =
        CategoryTheory.inv (DblCat.looseArrow.map₂ c.hom).toNatTrans := by
  have h1 := congrArg (fun τ => (DblCat.looseArrow.map₂ τ).toNatTrans) c.hom_inv_id
  have h2 := congrArg (fun τ => (DblCat.looseArrow.map₂ τ).toNatTrans) c.inv_hom_id
  rw [DblCat.looseArrow.map₂_comp, DblCat.looseArrow.map₂_id] at h1 h2
  have : IsIso (DblCat.looseArrow.map₂ c.hom).toNatTrans :=
    ⟨⟨(DblCat.looseArrow.map₂ c.inv).toNatTrans, h1, h2⟩⟩
  exact ⟨this, (cancel_epi (DblCat.looseArrow.map₂ c.hom).toNatTrans).mp
    (h1.trans (IsIso.hom_inv_id _).symm)⟩

private theorem inv_tight_map₂_congr {X Y : DblCat.{u, v, w, x}} {a₁ a₂ b₁ b₂ : X ⟶ Y}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (τ₁ : a₁ ⟶ b₁) (τ₂ : a₂ ⟶ b₂) (hτ : HEq τ₁ τ₂)
    [IsIso (DblCat.tight.map₂ τ₁).toNatTrans] :
    ∃ _ : IsIso (DblCat.tight.map₂ τ₂).toNatTrans,
      HEq (CategoryTheory.inv (DblCat.tight.map₂ τ₁).toNatTrans)
        (CategoryTheory.inv (DblCat.tight.map₂ τ₂).toNatTrans) := by
  subst ha hb
  obtain rfl := eq_of_heq hτ
  exact ⟨inferInstance, HEq.refl _⟩

private theorem inv_looseArrow_map₂_congr {X Y : DblCat.{u, v, w, x}} {a₁ a₂ b₁ b₂ : X ⟶ Y}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (τ₁ : a₁ ⟶ b₁) (τ₂ : a₂ ⟶ b₂) (hτ : HEq τ₁ τ₂)
    [IsIso (DblCat.looseArrow.map₂ τ₁).toNatTrans] :
    ∃ _ : IsIso (DblCat.looseArrow.map₂ τ₂).toNatTrans,
      HEq (CategoryTheory.inv (DblCat.looseArrow.map₂ τ₁).toNatTrans)
        (CategoryTheory.inv (DblCat.looseArrow.map₂ τ₂).toNatTrans) := by
  subst ha hb
  obtain rfl := eq_of_heq hτ
  exact ⟨inferInstance, HEq.refl _⟩

private theorem pseudoInverse_toFunctor {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.pseudoInverse.toFunctor = C.tight.inverse := by
  dsimp only [pseudoInverse]
  rw [PseudoDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor,
    PrelaxDoubleFunctor.ofLooseArrow_toFunctor]

private theorem symmAdj_toTight_heq {F : D ⟶ E} (C : CompatibleEquivalences F) :
    HEq C.symmAdj.toTight
      (C.tight.symm.toAdjunction.ofNatIsoRight (eqToIso C.tight_functor)) := by
  rw [symmAdj]
  exact (toTight_adjunctionOfLaxRightAdjoint F C.symmPrelaxAdj
    (hUnit := C.symmPrelaxAdj_isIso_unit_mate)
    (hComp := C.symmPrelaxAdj_isIso_comp_mate)).trans (heq_of_eq C.symmPrelaxAdj_adj₀)

private theorem toEquivalence_toTight_unitIso_hom {F : D ⟶ E} (C : CompatibleEquivalences F) :
    HEq C.toEquivalence.toTight.unitIso.hom C.tight.unitIso.hom := by
  obtain ⟨hi, hinv⟩ := tight_map₂_inv C.symmAdj.toDoubleEquivalence.counit
  have hc : HEq C.toEquivalence.toTight.unitIso.hom
      (CategoryTheory.inv (DblCat.tight.map₂
        C.symmAdj.toDoubleEquivalence.counit.hom).toNatTrans) := by
    rw [Bicategory.Equivalence.toTight_unitIso_hom]
    exact heq_of_eq hinv
  obtain ⟨hi2, heq1⟩ := inv_tight_map₂_congr
    (by rw [C.symmAdj.toDoubleEquivalence_hom, C.symmAdj.toDoubleEquivalence_inv]) rfl
    C.symmAdj.toDoubleEquivalence.counit.hom C.symmAdj.counit
    (heq_of_eq C.symmAdj.toDoubleEquivalence_counit_hom)
  have key : ∀ {G₀ : E.Obj ⥤ D.Obj} {F₀ : D.Obj ⥤ E.Obj}
      (_ : G₀ = C.tight.inverse) (hF : C.tight.functor = F₀)
      {G' : D ⟶ E} {F' : E ⟶ D} (_ : G'.toFunctor = F₀) (_ : F'.toFunctor = G₀)
      (c : G' ≫ F' ⟶ 𝟙 D) (adj₁ : G₀ ⊣ F₀)
      (_ : HEq (DblCat.tight.map₂ c).toNatTrans adj₁.counit)
      [IsIso (DblCat.tight.map₂ c).toNatTrans],
      HEq adj₁ (C.tight.symm.toAdjunction.ofNatIsoRight (eqToIso hF)) →
      HEq (CategoryTheory.inv (DblCat.tight.map₂ c).toNatTrans) C.tight.unitIso.hom := by
    intro _ _ rfl rfl G' F' hGm hFm c adj₁ hcou hi h
    obtain rfl := eq_of_heq h
    have hX : (DblCat.tight.map (G' ≫ F')).toFunctor = C.tight.functor ⋙ C.tight.inverse := by
      change G'.toFunctor ⋙ F'.toFunctor = _; rw [hGm, hFm]
    have aux : ∀ {X₁ : D.Obj ⥤ D.Obj} (_ : X₁ = C.tight.functor ⋙ C.tight.inverse)
        {Y₁ : D.Obj ⥤ D.Obj} (_ : Y₁ = 𝟭 D.Obj)
        (f₁ : X₁ ⟶ Y₁) (f₂ : C.tight.functor ⋙ C.tight.inverse ⟶ 𝟭 D.Obj)
        (_ : HEq f₁ f₂) (_ : IsIso f₁),
        f₂ ≫ C.tight.unitIso.hom = 𝟙 _ → HEq (CategoryTheory.inv f₁) C.tight.unitIso.hom := by
      rintro _ rfl _ rfl f₁ f₂ hf hi₁ hfg
      obtain rfl := eq_of_heq hf
      exact heq_of_eq (IsIso.inv_eq_of_hom_inv_id hfg)
    exact aux hX rfl _ _ hcou hi (by simp [CategoryTheory.Equivalence.unitInv])
  exact hc.trans (heq1.trans (key C.pseudoInverse_toFunctor C.tight_functor rfl rfl
    C.symmAdj.counit C.symmAdj.toTight
    (heq_of_eq (Bicategory.Adjunction.toTight_counit C.symmAdj).symm) C.symmAdj_toTight_heq))

private theorem toEquivalence_toTight_counitIso_hom {F : D ⟶ E} (C : CompatibleEquivalences F) :
    HEq C.toEquivalence.toTight.counitIso.hom C.tight.counitIso.hom := by
  obtain ⟨hi, hinv⟩ := tight_map₂_inv C.symmAdj.toDoubleEquivalence.unit
  have hc : HEq C.toEquivalence.toTight.counitIso.hom
      (CategoryTheory.inv (DblCat.tight.map₂
        C.symmAdj.toDoubleEquivalence.unit.hom).toNatTrans) := by
    rw [Bicategory.Equivalence.toTight_counitIso_hom]
    exact heq_of_eq hinv
  obtain ⟨hi2, heq1⟩ := inv_tight_map₂_congr rfl
    (by rw [C.symmAdj.toDoubleEquivalence_hom, C.symmAdj.toDoubleEquivalence_inv])
    C.symmAdj.toDoubleEquivalence.unit.hom C.symmAdj.unit
    (heq_of_eq C.symmAdj.toDoubleEquivalence_unit_hom)
  have key : ∀ {G₀ : E.Obj ⥤ D.Obj} {F₀ : D.Obj ⥤ E.Obj}
      (_ : G₀ = C.tight.inverse) (hF : C.tight.functor = F₀)
      {G' : D ⟶ E} {F' : E ⟶ D} (_ : G'.toFunctor = F₀) (_ : F'.toFunctor = G₀)
      (u : 𝟙 E ⟶ F' ≫ G') (adj₁ : G₀ ⊣ F₀)
      (_ : HEq (DblCat.tight.map₂ u).toNatTrans adj₁.unit)
      [IsIso (DblCat.tight.map₂ u).toNatTrans],
      HEq adj₁ (C.tight.symm.toAdjunction.ofNatIsoRight (eqToIso hF)) →
      HEq (CategoryTheory.inv (DblCat.tight.map₂ u).toNatTrans) C.tight.counitIso.hom := by
    intro _ _ rfl rfl G' F' hGm hFm u adj₁ hu hi h
    obtain rfl := eq_of_heq h
    have hY : (DblCat.tight.map (F' ≫ G')).toFunctor = C.tight.inverse ⋙ C.tight.functor := by
      change F'.toFunctor ⋙ G'.toFunctor = _; rw [hFm, hGm]
    have aux : ∀ {X₁ : E.Obj ⥤ E.Obj} (_ : X₁ = 𝟭 E.Obj)
        {Y₁ : E.Obj ⥤ E.Obj} (_ : Y₁ = C.tight.inverse ⋙ C.tight.functor)
        (f₁ : X₁ ⟶ Y₁) (f₂ : 𝟭 E.Obj ⟶ C.tight.inverse ⋙ C.tight.functor)
        (_ : HEq f₁ f₂) (_ : IsIso f₁),
        f₂ ≫ C.tight.counitIso.hom = 𝟙 _ → HEq (CategoryTheory.inv f₁) C.tight.counitIso.hom := by
      rintro _ rfl _ rfl f₁ f₂ hf hi₁ hfg
      obtain rfl := eq_of_heq hf
      exact heq_of_eq (IsIso.inv_eq_of_hom_inv_id hfg)
    exact aux rfl hY _ _ hu hi (by simp [CategoryTheory.Equivalence.counitInv])
  exact hc.trans (heq1.trans (key C.pseudoInverse_toFunctor C.tight_functor rfl rfl
    C.symmAdj.unit C.symmAdj.toTight
    (heq_of_eq (Bicategory.Adjunction.toTight_unit C.symmAdj).symm) C.symmAdj_toTight_heq))

@[simp]
theorem toEquivalence_toTight {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toEquivalence.toTight = C.tight := by
  have key : ∀ (e₁ e₂ : D.Obj ≌ E.Obj), e₁.functor = e₂.functor → e₁.inverse = e₂.inverse →
      HEq e₁.unitIso.hom e₂.unitIso.hom → HEq e₁.counitIso.hom e₂.counitIso.hom → e₁ = e₂ := by
    rintro ⟨f₁, g₁, u₁, c₁, t₁⟩ ⟨f₂, g₂, u₂, c₂, t₂⟩ rfl rfl hu hc
    obtain rfl := Iso.ext (eq_of_heq hu)
    obtain rfl := Iso.ext (eq_of_heq hc)
    rfl
  exact key _ _
    ((Bicategory.Equivalence.toTight_functor C.toEquivalence).trans
      ((congrArg (fun φ : D ⟶ E => φ.toFunctor) C.toEquivalence_hom).trans C.tight_functor.symm))
    ((Bicategory.Equivalence.toTight_inverse C.toEquivalence).trans (by
      rw [C.toEquivalence_inv]; exact C.pseudoInverse_toFunctor))
    C.toEquivalence_toTight_unitIso_hom C.toEquivalence_toTight_counitIso_hom

private theorem symmAdj_toLooseArrow_heq {F : D ⟶ E} (C : CompatibleEquivalences F) :
    HEq C.symmAdj.toLooseArrow C.symmPrelaxAdj.adj₁ := by
  rw [symmAdj]
  exact toLooseArrow_adjunctionOfLaxRightAdjoint F C.symmPrelaxAdj
    (hUnit := C.symmPrelaxAdj_isIso_unit_mate) (hComp := C.symmPrelaxAdj_isIso_comp_mate)

private theorem pseudoInverse_mapLooseArrow {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.pseudoInverse.toPrelaxDoubleFunctor.mapLooseArrow =
      (PrelaxDoubleFunctor.ofLooseArrow C.tight.inverse C.looseArrow.inverse
        C.inverse_src C.inverse_tgt).mapLooseArrow := by
  dsimp only [pseudoInverse]
  rw [PseudoDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor]

private theorem toEquivalence_toLooseArrow_unitIso_hom {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    HEq C.toEquivalence.toLooseArrow.unitIso.hom C.looseArrow.unitIso.hom := by
  obtain ⟨hi, hinv⟩ := looseArrow_map₂_inv C.symmAdj.toDoubleEquivalence.counit
  have hc : HEq C.toEquivalence.toLooseArrow.unitIso.hom
      (CategoryTheory.inv (DblCat.looseArrow.map₂
        C.symmAdj.toDoubleEquivalence.counit.hom).toNatTrans) := by
    rw [Bicategory.Equivalence.toLooseArrow_unitIso_hom]
    exact heq_of_eq hinv
  obtain ⟨hi2, heq1⟩ := inv_looseArrow_map₂_congr
    (by rw [C.symmAdj.toDoubleEquivalence_hom, C.symmAdj.toDoubleEquivalence_inv]) rfl
    C.symmAdj.toDoubleEquivalence.counit.hom C.symmAdj.counit
    (heq_of_eq C.symmAdj.toDoubleEquivalence_counit_hom)
  have key : ∀ {G₁ : LooseArrow E ⥤ LooseArrow D} {F₁ : LooseArrow D ⥤ LooseArrow E}
      (hG' : C.looseArrow.inverse = G₁) (hF : C.looseArrow.functor = F₁)
      {G₂ : LooseArrow E ⥤ LooseArrow D} (_ : G₂ = G₁)
      {G' : D ⟶ E} {F' : E ⟶ D}
      (_ : G'.toPrelaxDoubleFunctor.mapLooseArrow = F₁)
      (_ : F'.toPrelaxDoubleFunctor.mapLooseArrow = G₂)
      (c : G' ≫ F' ⟶ 𝟙 D) (adj₁ : G₂ ⊣ F₁)
      (_ : HEq (DblCat.looseArrow.map₂ c).toNatTrans adj₁.counit)
      [IsIso (DblCat.looseArrow.map₂ c).toNatTrans],
      HEq adj₁ ((C.looseArrow.symm.toAdjunction.ofNatIsoRight (eqToIso hF)).ofNatIsoLeft
        (eqToIso hG')) →
      HEq (CategoryTheory.inv (DblCat.looseArrow.map₂ c).toNatTrans) C.looseArrow.unitIso.hom := by
    intro _ _ rfl rfl _ rfl G' F' hGm hFm c adj₁ hcou hi h
    obtain rfl := eq_of_heq h
    have hX : (DblCat.looseArrow.map (G' ≫ F')).toFunctor =
        C.looseArrow.functor ⋙ C.looseArrow.inverse := by
      change G'.toPrelaxDoubleFunctor.mapLooseArrow ⋙
          F'.toPrelaxDoubleFunctor.mapLooseArrow = _
      rw [hGm, hFm]
    have aux : ∀ {X₁ : LooseArrow D.Obj ⥤ LooseArrow D.Obj}
        (_ : X₁ = C.looseArrow.functor ⋙ C.looseArrow.inverse)
        {Y₁ : LooseArrow D.Obj ⥤ LooseArrow D.Obj} (_ : Y₁ = 𝟭 _)
        (f₁ : X₁ ⟶ Y₁) (f₂ : C.looseArrow.functor ⋙ C.looseArrow.inverse ⟶ 𝟭 _)
        (_ : HEq f₁ f₂) (_ : IsIso f₁),
        f₂ ≫ C.looseArrow.unitIso.hom = 𝟙 _ →
        HEq (CategoryTheory.inv f₁) C.looseArrow.unitIso.hom := by
      rintro _ rfl _ rfl f₁ f₂ hf hi₁ hfg
      obtain rfl := eq_of_heq hf
      exact heq_of_eq (IsIso.inv_eq_of_hom_inv_id hfg)
    exact aux hX rfl _ _ hcou hi (by simp [CategoryTheory.Equivalence.unitInv])
  exact hc.trans (heq1.trans (key (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow C.tight.inverse
    C.looseArrow.inverse C.inverse_src C.inverse_tgt).symm
    C.looseArrow_functor C.pseudoInverse_mapLooseArrow rfl rfl C.symmAdj.counit
    C.symmAdj.toLooseArrow (heq_of_eq (Bicategory.Adjunction.toLooseArrow_counit C.symmAdj).symm)
    (C.symmAdj_toLooseArrow_heq.trans (heq_of_eq C.symmPrelaxAdj_adj₁))))

private theorem toEquivalence_toLooseArrow_counitIso_hom {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    HEq C.toEquivalence.toLooseArrow.counitIso.hom C.looseArrow.counitIso.hom := by
  obtain ⟨hi, hinv⟩ := looseArrow_map₂_inv C.symmAdj.toDoubleEquivalence.unit
  have hc : HEq C.toEquivalence.toLooseArrow.counitIso.hom
      (CategoryTheory.inv (DblCat.looseArrow.map₂
        C.symmAdj.toDoubleEquivalence.unit.hom).toNatTrans) := by
    rw [Bicategory.Equivalence.toLooseArrow_counitIso_hom]
    exact heq_of_eq hinv
  obtain ⟨hi2, heq1⟩ := inv_looseArrow_map₂_congr rfl
    (by rw [C.symmAdj.toDoubleEquivalence_hom, C.symmAdj.toDoubleEquivalence_inv])
    C.symmAdj.toDoubleEquivalence.unit.hom C.symmAdj.unit
    (heq_of_eq C.symmAdj.toDoubleEquivalence_unit_hom)
  have key : ∀ {G₁ : LooseArrow E ⥤ LooseArrow D} {F₁ : LooseArrow D ⥤ LooseArrow E}
      (hG' : C.looseArrow.inverse = G₁) (hF : C.looseArrow.functor = F₁)
      {G₂ : LooseArrow E ⥤ LooseArrow D} (_ : G₂ = G₁)
      {G' : D ⟶ E} {F' : E ⟶ D}
      (_ : G'.toPrelaxDoubleFunctor.mapLooseArrow = F₁)
      (_ : F'.toPrelaxDoubleFunctor.mapLooseArrow = G₂)
      (u : 𝟙 E ⟶ F' ≫ G') (adj₁ : G₂ ⊣ F₁)
      (_ : HEq (DblCat.looseArrow.map₂ u).toNatTrans adj₁.unit)
      [IsIso (DblCat.looseArrow.map₂ u).toNatTrans],
      HEq adj₁ ((C.looseArrow.symm.toAdjunction.ofNatIsoRight (eqToIso hF)).ofNatIsoLeft
        (eqToIso hG')) →
      HEq (CategoryTheory.inv (DblCat.looseArrow.map₂ u).toNatTrans)
        C.looseArrow.counitIso.hom := by
    intro _ _ rfl rfl _ rfl G' F' hGm hFm u adj₁ hu hi h
    obtain rfl := eq_of_heq h
    have hY : (DblCat.looseArrow.map (F' ≫ G')).toFunctor =
        C.looseArrow.inverse ⋙ C.looseArrow.functor := by
      change F'.toPrelaxDoubleFunctor.mapLooseArrow ⋙
          G'.toPrelaxDoubleFunctor.mapLooseArrow = _
      rw [hFm, hGm]
    have aux : ∀ {X₁ : LooseArrow E.Obj ⥤ LooseArrow E.Obj} (_ : X₁ = 𝟭 _)
        {Y₁ : LooseArrow E.Obj ⥤ LooseArrow E.Obj}
        (_ : Y₁ = C.looseArrow.inverse ⋙ C.looseArrow.functor)
        (f₁ : X₁ ⟶ Y₁) (f₂ : 𝟭 _ ⟶ C.looseArrow.inverse ⋙ C.looseArrow.functor)
        (_ : HEq f₁ f₂) (_ : IsIso f₁),
        f₂ ≫ C.looseArrow.counitIso.hom = 𝟙 _ →
        HEq (CategoryTheory.inv f₁) C.looseArrow.counitIso.hom := by
      rintro _ rfl _ rfl f₁ f₂ hf hi₁ hfg
      obtain rfl := eq_of_heq hf
      exact heq_of_eq (IsIso.inv_eq_of_hom_inv_id hfg)
    exact aux rfl hY _ _ hu hi (by simp [CategoryTheory.Equivalence.counitInv])
  exact hc.trans (heq1.trans (key (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow C.tight.inverse
    C.looseArrow.inverse C.inverse_src C.inverse_tgt).symm
    C.looseArrow_functor C.pseudoInverse_mapLooseArrow rfl rfl C.symmAdj.unit
    C.symmAdj.toLooseArrow (heq_of_eq (Bicategory.Adjunction.toLooseArrow_unit C.symmAdj).symm)
    (C.symmAdj_toLooseArrow_heq.trans (heq_of_eq C.symmPrelaxAdj_adj₁))))

@[simp]
theorem toEquivalence_toLooseArrow {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toEquivalence.toLooseArrow = C.looseArrow := by
  have key : ∀ (e₁ e₂ : LooseArrow D.Obj ≌ LooseArrow E.Obj),
      e₁.functor = e₂.functor → e₁.inverse = e₂.inverse →
      HEq e₁.unitIso.hom e₂.unitIso.hom → HEq e₁.counitIso.hom e₂.counitIso.hom → e₁ = e₂ := by
    rintro ⟨f₁, g₁, u₁, c₁, t₁⟩ ⟨f₂, g₂, u₂, c₂, t₂⟩ rfl rfl hu hc
    obtain rfl := Iso.ext (eq_of_heq hu)
    obtain rfl := Iso.ext (eq_of_heq hc)
    rfl
  exact key _ _
    ((Bicategory.Equivalence.toLooseArrow_functor C.toEquivalence).trans
      ((congrArg (fun φ : D ⟶ E => φ.toPrelaxDoubleFunctor.mapLooseArrow)
        C.toEquivalence_hom).trans C.looseArrow_functor.symm))
    ((Bicategory.Equivalence.toLooseArrow_inverse C.toEquivalence).trans (by
      rw [toEquivalence_inv, pseudoInverse,
        PseudoDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor,
        PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow]))
    C.toEquivalence_toLooseArrow_unitIso_hom C.toEquivalence_toLooseArrow_counitIso_hom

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

private theorem toCompatibleEquivalences_symmPrelaxAdj_adj₀ (e : Bicategory.Equivalence D E) :
    e.toCompatibleEquivalences.symmPrelaxAdj.adj₀ ≍ e.symm.adj.toOplaxLax.adj₀ := by
  have h1 : ∀ a : E.Obj,
      (e.toTight.symm.toAdjunction.ofNatIsoRight
        (eqToIso (rfl : e.toTight.functor = e.hom.toFunctor))).unit.app a =
        e.toTight.counitIso.inv.app a := by
    intro a
    simp
  have h2 : ∀ a : E.Obj, e.toTight.counitIso.inv.app a = e.symm.adj.toTight.unit.app a := by
    intro a
    apply (cancel_epi (e.toTight.counitIso.hom.app a)).mp
    rw [e.toTight.counitIso.hom_inv_id_app, e.toTight_counitIso_hom, Adjunction.toTight_unit]
    have hunit : e.symm.adj.unit = e.counit.inv := rfl
    rw [hunit]
    have hm := congrArg (fun τ => (DblCat.tight.map₂ τ).toNatTrans) e.counit.hom_inv_id
    rw [DblCat.tight.map₂_comp, DblCat.tight.map₂_id] at hm
    exact (NatTrans.congr_app hm a).symm
  have key : ∀ {G₀ : E.Obj ⥤ D.Obj} {F₀ : D.Obj ⥤ E.Obj}
      (_ : e.toTight.inverse = G₀) (_ : e.toTight.functor = F₀) (adj' : G₀ ⊣ F₀),
      (∀ a : E.Obj, HEq (e.toTight.counitIso.inv.app a) (adj'.unit.app a)) →
      HEq (e.toTight.symm.toAdjunction.ofNatIsoRight
        (eqToIso (rfl : e.toTight.functor = e.hom.toFunctor))) adj' := by
    intro G₀ F₀ rfl rfl adj' hadj
    apply heq_of_eq
    apply CategoryTheory.Adjunction.ext
    ext a
    exact (h1 a).trans (eq_of_heq (hadj a))
  rw [DblCat.CompatibleEquivalences.symmPrelaxAdj_adj₀, Adjunction.toOplaxLax_adj₀]
  exact key e.toTight_inverse e.toTight_functor e.symm.adj.toTight (fun a => heq_of_eq (h2 a))

private theorem toCompatibleEquivalences_symmPrelaxAdj_adj₁ (e : Bicategory.Equivalence D E) :
    e.toCompatibleEquivalences.symmPrelaxAdj.adj₁ ≍ e.symm.adj.toOplaxLax.adj₁ := by
  have h1 : ∀ X : LooseArrow E.Obj,
      (e.toLooseArrow.symm.toAdjunction.ofNatIsoRight
        (eqToIso (rfl : e.toLooseArrow.functor =
          e.hom.toPrelaxDoubleFunctor.mapLooseArrow))).unit.app X =
        e.toLooseArrow.counitIso.inv.app X := by
    intro X
    simp
  have h2 : ∀ X : LooseArrow E.Obj,
      e.toLooseArrow.counitIso.inv.app X = e.symm.adj.toLooseArrow.unit.app X := by
    intro X
    apply (cancel_epi (e.toLooseArrow.counitIso.hom.app X)).mp
    rw [e.toLooseArrow.counitIso.hom_inv_id_app, e.toLooseArrow_counitIso_hom,
      Adjunction.toLooseArrow_unit]
    have hunit : e.symm.adj.unit = e.counit.inv := rfl
    rw [hunit]
    have hm := congrArg (fun τ => (DblCat.looseArrow.map₂ τ).toNatTrans) e.counit.hom_inv_id
    rw [DblCat.looseArrow.map₂_comp, DblCat.looseArrow.map₂_id] at hm
    exact (NatTrans.congr_app hm X).symm
  have key : ∀ {G₁ : LooseArrow E ⥤ LooseArrow D} {F₁ : LooseArrow D ⥤ LooseArrow E}
      (hG : G₁ = e.toLooseArrow.inverse) (_ : e.toLooseArrow.functor = F₁)
      (adj' : e.toLooseArrow.inverse ⊣ F₁),
      (∀ X : LooseArrow E.Obj, HEq (e.toLooseArrow.counitIso.inv.app X) (adj'.unit.app X)) →
      HEq ((e.toLooseArrow.symm.toAdjunction.ofNatIsoRight
          (eqToIso (rfl : e.toLooseArrow.functor =
            e.hom.toPrelaxDoubleFunctor.mapLooseArrow))).ofNatIsoLeft
        (eqToIso hG.symm)) adj' := by
    intro G₁ F₁ rfl rfl adj' hadj
    apply heq_of_eq
    apply CategoryTheory.Adjunction.ext
    apply NatTrans.ext
    funext X
    rw [CategoryTheory.Adjunction.ofNatIsoLeft_unit]
    simp only [NatTrans.comp_app, eqToIso_refl, Iso.refl_hom, Functor.whiskerRight_app,
      NatTrans.id_app, Functor.map_id]
    exact (Category.comp_id _).trans ((h1 X).trans (eq_of_heq (hadj X)))
  rw [DblCat.CompatibleEquivalences.symmPrelaxAdj_adj₁, Adjunction.toOplaxLax_adj₁]
  exact key (PrelaxDoubleFunctor.ofLooseArrow_mapLooseArrow
    e.toCompatibleEquivalences.tight.inverse e.toCompatibleEquivalences.looseArrow.inverse
    _ _) e.toLooseArrow_functor e.symm.adj.toLooseArrow (fun X => heq_of_eq (h2 X))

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

/-- Reconstructing a double equivalence from its unpacked compatible equivalences recovers the
original double equivalence. -/
@[simp]
theorem toEquivalence_toCompatibleEquivalences (e : Bicategory.Equivalence D E) :
    e.toCompatibleEquivalences.toEquivalence = e := by
  let C := e.toCompatibleEquivalences
  have hinv : C.toEquivalence.inv = e.inv := toEquivalence_toCompatibleEquivalences_inv e
  have hunit : HEq C.toEquivalence.unit e.unit := by
    have key : ∀ {F' : D ⟶ E} {G' : E ⟶ D}
        (_ : C.toEquivalence.hom = F') (_ : C.toEquivalence.inv = G')
        (eqv : CategoryTheory.Equivalence (LooseArrow D) (LooseArrow E))
        (_ : C.toEquivalence.toLooseArrow = eqv)
        (u₁ : 𝟙 D ≅ C.toEquivalence.hom ≫ C.toEquivalence.inv) (u₂ : 𝟙 D ≅ F' ≫ G'),
        HEq eqv.unitIso.hom u₂.hom.toPrelaxTightTrans.toLooseArrowNatTrans →
        HEq C.toEquivalence.toLooseArrow.unitIso.hom
          u₁.hom.toPrelaxTightTrans.toLooseArrowNatTrans → HEq u₁ u₂ := by
      intro _ _ rfl rfl eqv rfl u₁ u₂ h₂ h₁
      rw [heq_iff_eq]
      refine Iso.ext <| LaxTightTrans.ext_toPrelax <|
        (PrelaxTightTrans.mapLooseArrowFunctor D D).map_injective ?_
      change u₁.hom.toPrelaxTightTrans.toLooseArrowNatTrans =
        u₂.hom.toPrelaxTightTrans.toLooseArrowNatTrans
      exact (eq_of_heq h₁).symm.trans (eq_of_heq h₂)
    exact key C.toEquivalence_hom hinv e.toLooseArrow C.toEquivalence_toLooseArrow
      C.toEquivalence.unit e.unit
      (heq_of_eq e.toLooseArrow_unitIso_hom) (heq_of_eq C.toEquivalence.toLooseArrow_unitIso_hom)
  have hcounit : HEq C.toEquivalence.counit e.counit := by
    have key : ∀ {F' : D ⟶ E} {G' : E ⟶ D}
        (_ : C.toEquivalence.hom = F') (_ : C.toEquivalence.inv = G')
        (eqv : CategoryTheory.Equivalence (LooseArrow D) (LooseArrow E))
        (_ : C.toEquivalence.toLooseArrow = eqv)
        (c₁ : C.toEquivalence.inv ≫ C.toEquivalence.hom ≅ 𝟙 E) (c₂ : G' ≫ F' ≅ 𝟙 E),
        HEq eqv.counitIso.hom c₂.hom.toPrelaxTightTrans.toLooseArrowNatTrans →
        HEq C.toEquivalence.toLooseArrow.counitIso.hom
          c₁.hom.toPrelaxTightTrans.toLooseArrowNatTrans → HEq c₁ c₂ := by
      intro _ _ rfl rfl eqv rfl c₁ c₂ h₂ h₁
      rw [heq_iff_eq]
      refine Iso.ext <| LaxTightTrans.ext_toPrelax <|
        (PrelaxTightTrans.mapLooseArrowFunctor E E).map_injective ?_
      change c₁.hom.toPrelaxTightTrans.toLooseArrowNatTrans =
        c₂.hom.toPrelaxTightTrans.toLooseArrowNatTrans
      exact (eq_of_heq h₁).symm.trans (eq_of_heq h₂)
    exact key C.toEquivalence_hom hinv e.toLooseArrow C.toEquivalence_toLooseArrow
      C.toEquivalence.counit e.counit
      (heq_of_eq e.toLooseArrow_counitIso_hom)
      (heq_of_eq C.toEquivalence.toLooseArrow_counitIso_hom)
  exact Bicategory.Equivalence.ext C.toEquivalence_hom hinv hunit hcounit

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}}

/-- Unpacking a reconstructed double equivalence recovers the original compatible equivalences. -/
@[simp]
theorem CompatibleEquivalences.toCompatibleEquivalences_toEquivalence {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.toEquivalence.toCompatibleEquivalences = C := by
  apply CompatibleEquivalences.ext
  · exact C.toEquivalence_toTight
  · exact C.toEquivalence_toLooseArrow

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
