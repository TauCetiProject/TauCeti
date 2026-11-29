/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import TauCeti.CategoryTheory.NatTrans

/-!
# Recovering a presheaf from restrictions to stages

When the stage functors present all objects and morphisms of a category, a presheaf
is recovered by taking the colimit of the left Kan extensions of its restrictions.
We express the stage comparisons by natural isomorphisms.

This is the presheaf counterpart of [Stacks Project, Lemma 7.18.5](https://stacks.math.columbia.edu/tag/0EXJ).
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {I C A : Type*} [Category* I] [Category* C] [Category* A]
variable {D : I → Type*} [∀ i, Category (D i)]
variable (u : ∀ i, D i ⥤ C)
variable (T : ∀ ⦃i j : I⦄, (i ⟶ j) → D i ⥤ D j)
variable (e : ∀ ⦃i j : I⦄ (a : i ⟶ j), T a ⋙ u j ≅ u i)

private lemma stageNaturalOfCommonPresentations {P Q : C ⥤ A}
    (σ : ∀ i, u i ⋙ P ⟶ u i ⋙ Q)
    (compat : ∀ ⦃i j : I⦄ (a : i ⟶ j) (V : D i),
      (σ i).app V = P.map ((e a).inv.app V) ≫ (σ j).app ((T a).obj V) ≫
        Q.map ((e a).hom.app V))
    (hMor : ∀ ⦃i j : I⦄ (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W),
      ∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W),
        (u k).map g ≫ (e b).hom.app W = (e a).hom.app V ≫ f)
    {i j : I} (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W) :
    P.map f ≫ (σ j).app W = (σ i).app V ≫ Q.map f := by
  obtain ⟨k, a, b, g, hg⟩ := hMor V W f
  have hf : f = (e a).inv.app V ≫ (u k).map g ≫ (e b).hom.app W := by
    rw [hg, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have hn := (σ k).naturality g
  simp only [Functor.comp_map] at hn
  have hb : P.map ((e b).hom.app W) ≫ P.map ((e b).inv.app W) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  have ha : Q.map ((e a).hom.app V) ≫ Q.map ((e a).inv.app V) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  rw [hf, compat b W, compat a V]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (P.map ((e b).hom.app W)), hb,
    ← Category.assoc (Q.map ((e a).hom.app V)), ha]
  simp only [Category.id_comp]
  exact congrArg (fun l ↦ P.map ((e a).inv.app V) ≫ l) <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ Q.map ((e b).hom.app W)) hn).trans (Category.assoc _ _ _)

/-- A cocone from the left Kan extensions of a presheaf's stage restrictions is colimiting
when its legs are the counits, its transition maps respect the units, and every object
and morphism can be represented at a stage. -/
def isColimitOfStageRestrictions {S : I ⥤ C ⥤ A} (c : Cocone S)
    (τ : ∀ i, u i ⋙ c.pt ⟶ u i ⋙ S.obj i)
    [hKan : ∀ i, (S.obj i).IsLeftKanExtension (τ i)]
    (hCounit : ∀ (i : I) (V : D i), (τ i).app V ≫ (c.ι.app i).app ((u i).obj V) =
      𝟙 (c.pt.obj ((u i).obj V)))
    (hStage : ∀ ⦃i j : I⦄ (a : i ⟶ j) (V : D i),
      (τ i).app V ≫ (S.map a).app ((u i).obj V) =
        c.pt.map ((e a).inv.app V) ≫ (τ j).app ((T a).obj V) ≫
          (S.obj j).map ((e a).hom.app V))
    (hObj : ∀ X : C, ∃ i, ∃ V : D i, Nonempty ((u i).obj V ≅ X))
    (hMor : ∀ ⦃i j : I⦄ (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W),
      ∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W),
        (u k).map g ≫ (e b).hom.app W = (e a).hom.app V ≫ f) :
    IsColimit c := by
  classical
  let lift (s : Cocone S) (i : I) : u i ⋙ c.pt ⟶ u i ⋙ s.pt :=
    τ i ≫ whiskerLeft (u i) (s.ι.app i)
  have compat (s : Cocone S) {i j : I} (a : i ⟶ j) (V : D i) :
      (lift s i).app V =
        c.pt.map ((e a).inv.app V) ≫ (lift s j).app ((T a).obj V) ≫
          s.pt.map ((e a).hom.app V) := by
    have hw := NatTrans.congr_app (s.w a) ((u i).obj V)
    have hn := (s.ι.app j).naturality ((e a).hom.app V)
    simp only [NatTrans.comp_app] at hw
    simp only [lift, NatTrans.comp_app, whiskerLeft_app]
    rw [← hw, ← Category.assoc, hStage]
    simp only [Category.assoc, hn]
    rfl
  let rawDesc (s : Cocone S) := NatTrans.extendOfObjectPresentations u (lift s) hObj
    (by
      intro i j V W f
      exact stageNaturalOfCommonPresentations u T e (lift s)
        (fun {_ _} a V ↦ compat s a V) hMor V W f)
  let desc (s : Cocone S) := (rawDesc s).val
  have desc_app (s : Cocone S) (i : I) (V : D i) :
      (desc s).app ((u i).obj V) = (lift s i).app V := (rawDesc s).property i V
  refine IsColimit.mk desc (fun s i ↦ ?_) (fun s m hm ↦ ?_)
  · apply (S.obj i).hom_ext_of_isLeftKanExtension (τ i)
    apply NatTrans.ext
    funext V
    simp only [NatTrans.comp_app, whiskerLeft_app]
    rw [← Category.assoc, hCounit, desc_app]
    exact Category.id_comp _
  · apply NatTrans.ext
    funext X
    obtain ⟨i, V, ⟨eV⟩⟩ := hObj X
    have h := NatTrans.congr_app (hm i) ((u i).obj V)
    simp only [NatTrans.comp_app] at h
    have hi : m.app ((u i).obj V) = (desc s).app ((u i).obj V) := by
      rw [← Category.id_comp (m.app _), ← hCounit i V, Category.assoc, h, desc_app]
      rfl
    apply (cancel_epi (c.pt.map eV.hom)).mp
    exact (m.naturality eV.hom).trans
      ((congrArg (· ≫ s.pt.map eV.hom) hi).trans ((desc s).naturality eV.hom).symm)

end TauCeti
