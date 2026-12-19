/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.Const
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Basic
import TauCeti.AlgebraicTopology.ExtraDegeneracy
import TauCeti.CategoryTheory.Functor.Const

/-!
# Degree-zero and constant-functor comparisons for the Dold–Puppe functor

This file supplements `TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Basic` with the evaluation of
the Dold–Puppe functor `CategoryTheory.Functor.doldPuppeFunctor` on degree-zero chain complexes
`(ChainComplex.single₀ C).obj X` and on constant functors `(Functor.const C).obj B`.

## Main definitions and results

* `Functor.doldPuppeFunctorSingle₀HomotopyEquiv`, `Functor.doldPuppeFunctorSingle₀Hom`,
  `Functor.doldPuppeFunctorSingle₀Inv`: degree-zero comparison sending
  `(ChainComplex.single₀ C).obj X` to `(ChainComplex.single₀ D).obj (F.obj X)`.
* `Functor.doldPuppeFunctorConstHomotopyEquiv`, `Functor.doldPuppeFunctorConstHom`,
  `Functor.doldPuppeFunctorConstInv`: constant-functor comparison sending every `K`
  (including `K = 0`) to `(ChainComplex.single₀ D).obj B`.

## References

* A. Dold and D. Puppe, *Homologie nicht-additiver Funktoren. Anwendungen*, Ann. Inst. Fourier 11
  (1961), 201–312, §4.
-/

public noncomputable section

universe v u v' u'

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.DoldKan Idempotents.DoldKan
open SimplicialObject.Augmented

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]
  [IsIdempotentComplete C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

section ConstWhiskering

private def constWhiskeringIso (B : D) :
    ((Functor.const C).obj B).doldPuppeFunctor ≅ (Functor.const (ChainComplex C ℕ)).obj
      ((alternatingFaceMapComplex D).obj ((SimplicialObject.const D).obj B)) :=
  NatIso.ofComponents
    (fun K ↦ (alternatingFaceMapComplex D).mapIso
      ((Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).app B))
    (fun φ ↦ by
      rw [Functor.doldPuppeFunctor_map, Functor.const_obj_map, Functor.mapIso_hom]
      erw [Category.comp_id])

private lemma constWhiskeringIso_hom_app (B : D) (K : ChainComplex C ℕ) :
    (constWhiskeringIso (C := C) B).hom.app K = (alternatingFaceMapComplex D).map
      ((Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).hom.app B) := (rfl)

private lemma constWhiskeringIso_inv_app (B : D) (K : ChainComplex C ℕ) :
    (constWhiskeringIso (C := C) B).inv.app K = (alternatingFaceMapComplex D).map
      ((Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).inv.app B) := (rfl)

end ConstWhiskering

/-- **Degree-zero law**: for any object `X : C` and any functor `F : C ⥤ D` into a preadditive
category with a zero object, `F.doldPuppeFunctor.obj ((ChainComplex.single₀ C).obj X)` is
canonically chain homotopy equivalent to `(ChainComplex.single₀ D).obj (F.obj X)`. In particular,
when `X` is projective, `(ChainComplex.single₀ C).obj X` is a projective resolution of `X`, so the
derived functor of `F` recovers `F.obj X` concentrated in degree `0`. -/
def Functor.doldPuppeFunctorSingle₀HomotopyEquiv [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) (X : C) :
    HomotopyEquiv (F.doldPuppeFunctor.obj ((ChainComplex.single₀ C).obj X))
      ((ChainComplex.single₀ D).obj (F.obj X)) :=
  let isoSimp : ((SimplicialObject.whiskering C D).obj F).obj
        (Γ.obj ((ChainComplex.single₀ C).obj X)) ≅ (SimplicialObject.const D).obj (F.obj X) :=
    ((SimplicialObject.whiskering C D).obj F).mapIso (Γ.single₀Iso.app X) ≪≫ Functor.constComp _ X F
  (HomotopyEquiv.ofIso ((alternatingFaceMapComplex D).mapIso isoSimp)).trans
    (ExtraDegeneracy.const (F.obj X)).homotopyEquiv

@[simp] lemma Functor.doldPuppeFunctorSingle₀HomotopyEquiv_hom [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) (X : C) :
    (F.doldPuppeFunctorSingle₀HomotopyEquiv X).hom =
      (alternatingFaceMapComplex D).map
          (Functor.whiskerRight (Idempotents.DoldKan.Γ.single₀Iso.hom.app X) F) ≫
        (alternatingFaceMapComplex D).map (Functor.constComp _ X F).hom ≫
          AlgebraicTopology.AlternatingFaceMapComplex.ε.app
            (SimplicialObject.Augmented.const.obj (F.obj X)) := by
  simp only [Functor.doldPuppeFunctorSingle₀HomotopyEquiv, HomotopyEquiv.trans,
    HomotopyEquiv.ofIso, Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp,
    ExtraDegeneracy.const_homotopyEquiv_hom]
  exact Category.assoc _ _ _

@[simp] lemma Functor.doldPuppeFunctorSingle₀HomotopyEquiv_inv [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) (X : C) :
    (F.doldPuppeFunctorSingle₀HomotopyEquiv X).inv =
      (ChainComplex.fromSingle₀Equiv
          ((alternatingFaceMapComplex D).obj ((SimplicialObject.const D).obj (F.obj X)))
          (F.obj X)).symm (𝟙 (F.obj X)) ≫
        (alternatingFaceMapComplex D).map (Functor.constComp _ X F).inv ≫
          (alternatingFaceMapComplex D).map
            (Functor.whiskerRight (Idempotents.DoldKan.Γ.single₀Iso.inv.app X) F) := by
  dsimp only [Functor.doldPuppeFunctorSingle₀HomotopyEquiv, HomotopyEquiv.trans,
    HomotopyEquiv.ofIso, SimplicialObject.whiskering]
  simp only [Functor.mapIso_inv, Iso.trans_inv, Functor.map_comp, Iso.app_inv,
    whiskeringRight_obj_map, ExtraDegeneracy.const_homotopyEquiv_inv]
  rfl

/-- Natural transformation bundling the forward degree-zero comparison
`(F.doldPuppeFunctorSingle₀HomotopyEquiv X).hom` in `X`. -/
def Functor.doldPuppeFunctorSingle₀Hom [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) :
    ChainComplex.single₀ C ⋙ F.doldPuppeFunctor ⟶ F ⋙ ChainComplex.single₀ D where
  app X := (F.doldPuppeFunctorSingle₀HomotopyEquiv X).hom
  naturality _ _ f := by
    have h := (Functor.whiskerRight Idempotents.DoldKan.Γ.single₀Iso.hom
        ((SimplicialObject.whiskering C D).obj F ⋙ alternatingFaceMapComplex D) ≫
      Functor.whiskerRight (Functor.compConstIso _ F).symm.hom (alternatingFaceMapComplex D) ≫
      Functor.whiskerLeft F ExtraDegeneracy.constAugment).naturality f
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      ExtraDegeneracy.constAugment_app] at h
    rw [Functor.comp_map, Functor.doldPuppeFunctorSingle₀HomotopyEquiv_hom,
      Functor.doldPuppeFunctorSingle₀HomotopyEquiv_hom]; exact h

@[simp] lemma Functor.doldPuppeFunctorSingle₀Hom_app [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) (X : C) :
    F.doldPuppeFunctorSingle₀Hom.app X = (F.doldPuppeFunctorSingle₀HomotopyEquiv X).hom := (rfl)

/-- Natural transformation bundling the backward degree-zero comparison
`(F.doldPuppeFunctorSingle₀HomotopyEquiv X).inv` in `X`. -/
def Functor.doldPuppeFunctorSingle₀Inv [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) :
    F ⋙ ChainComplex.single₀ D ⟶ ChainComplex.single₀ C ⋙ F.doldPuppeFunctor where
  app X := (F.doldPuppeFunctorSingle₀HomotopyEquiv X).inv
  naturality _ _ f := by
    have h := (Functor.whiskerLeft F ExtraDegeneracy.constSection ≫
      Functor.whiskerRight (Functor.compConstIso _ F).symm.inv (alternatingFaceMapComplex D) ≫
      Functor.whiskerRight Idempotents.DoldKan.Γ.single₀Iso.inv
        ((SimplicialObject.whiskering C D).obj F ⋙ alternatingFaceMapComplex D)).naturality f
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      ExtraDegeneracy.constSection_app] at h
    rw [Functor.comp_map, Functor.doldPuppeFunctorSingle₀HomotopyEquiv_inv,
      Functor.doldPuppeFunctorSingle₀HomotopyEquiv_inv]; exact h

@[simp] lemma Functor.doldPuppeFunctorSingle₀Inv_app [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) (X : C) :
    F.doldPuppeFunctorSingle₀Inv.app X = (F.doldPuppeFunctorSingle₀HomotopyEquiv X).inv := (rfl)

@[reassoc (attr := simp)]
lemma Functor.doldPuppeFunctorSingle₀Inv_comp_hom [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) :
    F.doldPuppeFunctorSingle₀Inv ≫ F.doldPuppeFunctorSingle₀Hom =
      𝟙 (F ⋙ ChainComplex.single₀ D) := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  have hL : (F.doldPuppeFunctorSingle₀Inv ≫ F.doldPuppeFunctorSingle₀Hom).app X =
      ((ExtraDegeneracy.constSection (C := D)).app (F.obj X) ≫
        (alternatingFaceMapComplex D).map (Functor.constComp _ X F).inv ≫
        (alternatingFaceMapComplex D).map
          (Functor.whiskerRight (Idempotents.DoldKan.Γ.single₀Iso.inv.app X) F)) ≫
      ((alternatingFaceMapComplex D).map
          (Functor.whiskerRight (Idempotents.DoldKan.Γ.single₀Iso.hom.app X) F) ≫
        (alternatingFaceMapComplex D).map (Functor.constComp _ X F).hom ≫
        (ExtraDegeneracy.constAugment (C := D)).app (F.obj X)) := by
    simp only [NatTrans.comp_app, Functor.doldPuppeFunctorSingle₀Inv_app,
      Functor.doldPuppeFunctorSingle₀Hom_app, Functor.doldPuppeFunctorSingle₀HomotopyEquiv_inv,
      Functor.doldPuppeFunctorSingle₀HomotopyEquiv_hom, ExtraDegeneracy.constSection_app,
      ExtraDegeneracy.constAugment_app]; rfl
  rw [hL, NatTrans.id_app]; simp only [Category.assoc]
  have hSimp : (Functor.constComp _ X F).inv ≫
      Functor.whiskerRight (Idempotents.DoldKan.Γ.single₀Iso.inv.app X) F ≫
      Functor.whiskerRight (Idempotents.DoldKan.Γ.single₀Iso.hom.app X) F ≫
      (Functor.constComp _ X F).hom = 𝟙 ((SimplicialObject.const D).obj (F.obj X)) := by
    rw [← Functor.whiskerRight_comp_assoc, Iso.inv_hom_id_app]; simp
  rw [reassoc_of% (by rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hSimp,
    Functor.map_id] : (alternatingFaceMapComplex D).map (Functor.constComp _ X F).inv ≫
    (alternatingFaceMapComplex D).map
      (Functor.whiskerRight (Idempotents.DoldKan.Γ.single₀Iso.inv.app X) F) ≫
    (alternatingFaceMapComplex D).map
      (Functor.whiskerRight (Idempotents.DoldKan.Γ.single₀Iso.hom.app X) F) ≫
    (alternatingFaceMapComplex D).map (Functor.constComp _ X F).hom = 𝟙 _)]
  exact congrArg (·.app (F.obj X)) (ExtraDegeneracy.constSection_comp_constAugment (C := D))

/-- Naturality of `(F.doldPuppeFunctorSingle₀HomotopyEquiv X).hom` in `F`. -/
lemma NatTrans.doldPuppeFunctorSingle₀HomotopyEquiv_hom_naturality [HasZeroObject C]
    [HasZeroObject D] {F G : C ⥤ D} (α : F ⟶ G) (X : C) :
    ((doldPuppe C D).map α).app ((ChainComplex.single₀ C).obj X) ≫
        (G.doldPuppeFunctorSingle₀HomotopyEquiv X).hom =
      (F.doldPuppeFunctorSingle₀HomotopyEquiv X).hom ≫ (ChainComplex.single₀ D).map (α.app X) := by
  have h := (Functor.whiskerRight (Functor.whiskerLeft (SimplicialObject.whiskering C D)
        ((evaluation (SimplicialObject C) (SimplicialObject D)).map
          (Idempotents.DoldKan.Γ.single₀Iso.hom.app X))) (alternatingFaceMapComplex D) ≫
      Functor.whiskerRight
        (Functor.whiskeringRightCompEvaluationConstIso SimplexCategoryᵒᵖ D X).hom
        (alternatingFaceMapComplex D) ≫
      Functor.whiskerLeft ((evaluation C D).obj X) ExtraDegeneracy.constAugment).naturality α
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.whiskeringRightCompEvaluationConstIso_hom_app, ExtraDegeneracy.constAugment_app] at h
  rw [doldPuppe_map_app, Functor.doldPuppeFunctorSingle₀HomotopyEquiv_hom,
    Functor.doldPuppeFunctorSingle₀HomotopyEquiv_hom]; exact h

/-- Naturality of `(F.doldPuppeFunctorSingle₀HomotopyEquiv X).inv` in `F`. -/
lemma NatTrans.doldPuppeFunctorSingle₀HomotopyEquiv_inv_naturality [HasZeroObject C]
    [HasZeroObject D] {F G : C ⥤ D} (α : F ⟶ G) (X : C) :
    (ChainComplex.single₀ D).map (α.app X) ≫ (G.doldPuppeFunctorSingle₀HomotopyEquiv X).inv =
      (F.doldPuppeFunctorSingle₀HomotopyEquiv X).inv ≫
        ((doldPuppe C D).map α).app ((ChainComplex.single₀ C).obj X) := by
  have h := (Functor.whiskerLeft ((evaluation C D).obj X) ExtraDegeneracy.constSection ≫
      Functor.whiskerRight
        (Functor.whiskeringRightCompEvaluationConstIso SimplexCategoryᵒᵖ D X).inv
        (alternatingFaceMapComplex D) ≫
      Functor.whiskerRight (Functor.whiskerLeft (SimplicialObject.whiskering C D)
        ((evaluation (SimplicialObject C) (SimplicialObject D)).map
          (Idempotents.DoldKan.Γ.single₀Iso.inv.app X))) (alternatingFaceMapComplex D)).naturality α
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.whiskeringRightCompEvaluationConstIso_inv_app, ExtraDegeneracy.constSection_app] at h
  rw [doldPuppe_map_app, Functor.doldPuppeFunctorSingle₀HomotopyEquiv_inv,
    Functor.doldPuppeFunctorSingle₀HomotopyEquiv_inv]; exact h

/-- **Constant non-additive functor law**: for any object `B : D` and any chain complex
`K : ChainComplex C ℕ` (including `K = 0`), `((Functor.const C).obj B).doldPuppeFunctor.obj K` is
canonically chain homotopy equivalent to `(ChainComplex.single₀ D).obj B`. -/
def Functor.doldPuppeFunctorConstHomotopyEquiv [HasZeroObject D] (B : D) (K : ChainComplex C ℕ) :
    HomotopyEquiv (((Functor.const C).obj B).doldPuppeFunctor.obj K)
      ((ChainComplex.single₀ D).obj B) :=
  let isoSimp : ((SimplicialObject.whiskering C D).obj ((Functor.const C).obj B)).obj (Γ.obj K) ≅
      (SimplicialObject.const D).obj B := (Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).app B
  (HomotopyEquiv.ofIso ((alternatingFaceMapComplex D).mapIso isoSimp)).trans
    (ExtraDegeneracy.const B).homotopyEquiv

@[simp] lemma Functor.doldPuppeFunctorConstHomotopyEquiv_hom [HasZeroObject D]
    (B : D) (K : ChainComplex C ℕ) :
    (Functor.doldPuppeFunctorConstHomotopyEquiv B K).hom = (alternatingFaceMapComplex D).map
        ((Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).hom.app B) ≫
      AlgebraicTopology.AlternatingFaceMapComplex.ε.app
        (SimplicialObject.Augmented.const.obj B) := by
  dsimp only [Functor.doldPuppeFunctorConstHomotopyEquiv, HomotopyEquiv.trans, HomotopyEquiv.ofIso]
  rw [Functor.mapIso_hom, Iso.app_hom, ExtraDegeneracy.const_homotopyEquiv_hom]; rfl

@[simp] lemma Functor.doldPuppeFunctorConstHomotopyEquiv_inv [HasZeroObject D]
    (B : D) (K : ChainComplex C ℕ) :
    (Functor.doldPuppeFunctorConstHomotopyEquiv B K).inv =
      (ChainComplex.fromSingle₀Equiv ((alternatingFaceMapComplex D).obj
          ((SimplicialObject.const D).obj B)) B).symm (𝟙 B) ≫
        (alternatingFaceMapComplex D).map
          ((Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).inv.app B) := by
  dsimp only [Functor.doldPuppeFunctorConstHomotopyEquiv, HomotopyEquiv.trans, HomotopyEquiv.ofIso]
  rw [Functor.mapIso_inv, Iso.app_inv, ExtraDegeneracy.const_homotopyEquiv_inv]

variable (C) in
/-- Natural transformation bundling the forward constant-functor comparison
`(Functor.doldPuppeFunctorConstHomotopyEquiv B K).hom` in `K`. -/
def Functor.doldPuppeFunctorConstHom [HasZeroObject D] (B : D) :
    ((Functor.const C).obj B).doldPuppeFunctor ⟶
      (Functor.const (ChainComplex C ℕ)).obj ((ChainComplex.single₀ D).obj B) where
  app K := (Functor.doldPuppeFunctorConstHomotopyEquiv B K).hom
  naturality _ _ φ := by
    have h := ((constWhiskeringIso (C := C) B).hom ≫ (Functor.const (ChainComplex C ℕ)).map
      ((ExtraDegeneracy.constAugment (C := D)).app B)).naturality φ
    simp only [NatTrans.comp_app, constWhiskeringIso_hom_app, ExtraDegeneracy.constAugment_app,
      Functor.const_obj_map] at h
    rw [Functor.doldPuppeFunctorConstHomotopyEquiv_hom,
      Functor.doldPuppeFunctorConstHomotopyEquiv_hom]; exact h

@[simp] lemma Functor.doldPuppeFunctorConstHom_app [HasZeroObject D] (B : D)
    (K : ChainComplex C ℕ) :
    (Functor.doldPuppeFunctorConstHom C B).app K =
      (Functor.doldPuppeFunctorConstHomotopyEquiv B K).hom := (rfl)

variable (C) in
/-- Natural transformation bundling the backward constant-functor comparison
`(Functor.doldPuppeFunctorConstHomotopyEquiv B K).inv` in `K`. -/
def Functor.doldPuppeFunctorConstInv [HasZeroObject D] (B : D) :
    (Functor.const (ChainComplex C ℕ)).obj ((ChainComplex.single₀ D).obj B) ⟶
      ((Functor.const C).obj B).doldPuppeFunctor where
  app K := (Functor.doldPuppeFunctorConstHomotopyEquiv B K).inv
  naturality _ _ φ := by
    have h := ((Functor.const (ChainComplex C ℕ)).map
        ((ExtraDegeneracy.constSection (C := D)).app B) ≫
      (constWhiskeringIso (C := C) B).inv).naturality φ
    simp only [NatTrans.comp_app, constWhiskeringIso_inv_app, ExtraDegeneracy.constSection_app,
      Functor.const_obj_map] at h
    rw [Functor.doldPuppeFunctorConstHomotopyEquiv_inv,
      Functor.doldPuppeFunctorConstHomotopyEquiv_inv]; exact h

@[simp] lemma Functor.doldPuppeFunctorConstInv_app [HasZeroObject D] (B : D)
    (K : ChainComplex C ℕ) :
    (Functor.doldPuppeFunctorConstInv C B).app K =
      (Functor.doldPuppeFunctorConstHomotopyEquiv B K).inv := (rfl)

@[reassoc (attr := simp)]
lemma Functor.doldPuppeFunctorConstInv_comp_hom [HasZeroObject D] (B : D) :
    Functor.doldPuppeFunctorConstInv C B ≫ Functor.doldPuppeFunctorConstHom C B =
      𝟙 ((Functor.const (ChainComplex C ℕ)).obj ((ChainComplex.single₀ D).obj B)) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  have hL : (Functor.doldPuppeFunctorConstInv C B ≫ Functor.doldPuppeFunctorConstHom C B).app K =
      ((ExtraDegeneracy.constSection (C := D)).app B ≫ (alternatingFaceMapComplex D).map
        ((Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).inv.app B)) ≫
      ((alternatingFaceMapComplex D).map
          ((Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).hom.app B) ≫
        (ExtraDegeneracy.constAugment (C := D)).app B) := by
    simp only [NatTrans.comp_app, Functor.doldPuppeFunctorConstInv_app,
      Functor.doldPuppeFunctorConstHom_app, Functor.doldPuppeFunctorConstHomotopyEquiv_inv,
      Functor.doldPuppeFunctorConstHomotopyEquiv_hom, ExtraDegeneracy.constSection_app,
      ExtraDegeneracy.constAugment_app]; rfl
  rw [hL, NatTrans.id_app, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    Functor.map_id, Category.id_comp]
  exact congrArg (·.app B) (ExtraDegeneracy.constSection_comp_constAugment (C := D))

/-- Naturality of `(Functor.doldPuppeFunctorConstHomotopyEquiv B K).hom` in `B`. -/
lemma Functor.doldPuppeFunctorConstHomotopyEquiv_hom_naturality_left [HasZeroObject D]
    {B B' : D} (g : B ⟶ B') (K : ChainComplex C ℕ) :
    ((doldPuppe C D).map ((Functor.const C).map g)).app K ≫
        (Functor.doldPuppeFunctorConstHomotopyEquiv B' K).hom =
      (Functor.doldPuppeFunctorConstHomotopyEquiv B K).hom ≫ (ChainComplex.single₀ D).map g := by
  have h := (Functor.whiskerRight (Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).hom
    (alternatingFaceMapComplex D) ≫ ExtraDegeneracy.constAugment).naturality g
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ExtraDegeneracy.constAugment_app] at h
  rw [doldPuppe_map_app, Functor.doldPuppeFunctorConstHomotopyEquiv_hom,
    Functor.doldPuppeFunctorConstHomotopyEquiv_hom]; exact h

/-- Naturality of `(Functor.doldPuppeFunctorConstHomotopyEquiv B K).inv` in `B`. -/
lemma Functor.doldPuppeFunctorConstHomotopyEquiv_inv_naturality_left [HasZeroObject D]
    {B B' : D} (g : B ⟶ B') (K : ChainComplex C ℕ) :
    (ChainComplex.single₀ D).map g ≫ (Functor.doldPuppeFunctorConstHomotopyEquiv B' K).inv =
      (Functor.doldPuppeFunctorConstHomotopyEquiv B K).inv ≫
        ((doldPuppe C D).map ((Functor.const C).map g)).app K := by
  have h := (ExtraDegeneracy.constSection ≫ Functor.whiskerRight
    (Functor.constCompWhiskeringLeftIso _ (Γ.obj K)).inv
    (alternatingFaceMapComplex D)).naturality g
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ExtraDegeneracy.constSection_app] at h
  rw [doldPuppe_map_app, Functor.doldPuppeFunctorConstHomotopyEquiv_inv,
    Functor.doldPuppeFunctorConstHomotopyEquiv_inv]; exact h

end CategoryTheory
