/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Associativity of Leibniz products

A comparison of two ways to compose bifunctors induces a comparison of the iterated
Leibniz products when the outer functors preserve the inner pushout squares.
-/

public noncomputable section

namespace CategoryTheory.Functor

open Limits

variable {A B C D E M : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E] [Category* M]
  {F : A ⥤ B ⥤ D} {G : D ⥤ C ⥤ M} {H : B ⥤ C ⥤ E} {K : A ⥤ E ⥤ M}
  {a a' : A} {b b' : B} {c c' : C} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}

/-- A natural comparison between the two parenthesisations of three inputs. -/
structure ProductComparison (F : A ⥤ B ⥤ D) (G : D ⥤ C ⥤ M) (H : B ⥤ C ⥤ E)
    (K : A ⥤ E ⥤ M) where
  /-- Component at the three objects. -/
  app (x : A) (y : B) (z : C) : (G.obj ((F.obj x).obj y)).obj z ≅ (K.obj x).obj ((H.obj y).obj z)
  /-- Naturality in the first variable. -/
  first {x x' : A} (i : x ⟶ x') (y : B) (z : C) :
    (G.map ((F.map i).app y)).app z ≫ (app x' y z).hom =
      (app x y z).hom ≫ (K.map i).app ((H.obj y).obj z)
  /-- Naturality in the second variable. -/
  middle (x : A) {y y' : B} (j : y ⟶ y') (z : C) :
    (G.map ((F.obj x).map j)).app z ≫ (app x y' z).hom =
      (app x y z).hom ≫ (K.obj x).map ((H.map j).app z)
  /-- Naturality in the third variable. -/
  last (x : A) (y : B) {z z' : C} (k : z ⟶ z') :
    (G.obj ((F.obj x).obj y)).map k ≫ (app x y z').hom =
      (app x y z).hom ≫ (K.obj x).map ((H.obj y).map k)

namespace ProductComparison

variable (e : ProductComparison F G H K) (p : F.PushoutObjObj f g) (q : H.PushoutObjObj g h)
  (l : G.PushoutObjObj p.ι h) (r : K.PushoutObjObj f q.ι)

attribute [reassoc] first middle last

variable [PreservesColimit (span ((F.map f).app b) ((F.obj a).map g)) (G.flip.obj c)]
  [PreservesColimit (span ((F.map f).app b) ((F.obj a).map g)) (G.flip.obj c')]

private def inner : (G.obj p.pt).obj c' ⟶ r.pt :=
  ((G.flip.obj c').map_isPushout p.isPushout).desc
    ((e.app a' b c').hom ≫ (K.obj a').map q.inr ≫ r.inl)
    ((e.app a b' c').hom ≫ r.inr) (by
      change (G.map _).app _ ≫ _ = (G.map _).app _ ≫ _
      rw [first_assoc, middle_assoc, ← NatTrans.naturality_assoc, r.isPushout.w,
        ← map_comp_assoc, q.inr_ι])

@[reassoc] private lemma slide {x y : D} (i : x ⟶ y) (k : c ⟶ c') :
    (G.flip.obj c).map i ≫ (G.obj y).map k = (G.obj x).map k ≫ (G.flip.obj c').map i :=
  (G.map i).naturality k |>.symm

private def forward : l.pt ⟶ r.pt :=
  l.isPushout.desc ((e.app a' b' c).hom ≫ (K.obj a').map q.inl ≫ r.inl)
    (e.inner p q r) (by
      apply ((G.flip.obj c).map_isPushout p.isPushout).hom_ext
      · change _ ≫ (G.flip.obj c).map p.ι ≫ _ = _
        rw [← Category.assoc, ← map_comp, p.inl_ι]
        rw [slide_assoc]
        unfold inner
        rw [IsPushout.inl_desc]
        simp only [flip_obj_map, middle_assoc, last_assoc, ← map_comp_assoc, q.isPushout.w]
      · change _ ≫ (G.flip.obj c).map p.ι ≫ _ = _
        rw [← Category.assoc, ← map_comp, p.inr_ι]
        rw [slide_assoc]
        unfold inner
        rw [IsPushout.inr_desc]
        simp only [flip_obj_map, first_assoc, last_assoc, ← NatTrans.naturality_assoc,
          r.isPushout.w, ← map_comp_assoc, q.inl_ι])

private def reverse : ProductComparison H.flip K.flip F.flip G.flip where
  app x y z := (e.app z y x).symm
  first i y z := by
    simp only [flip_obj_obj, flip_map_app, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, last, Iso.inv_hom_id_assoc]
  middle x _ _ j z := by
    simp only [flip_obj_obj, flip_map_app, flip_obj_map, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, middle, Iso.inv_hom_id_assoc]
  last x y _ _ k := by
    simp only [flip_obj_obj, flip_obj_map, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, first, Iso.inv_hom_id_assoc]

private lemma comm :
    e.forward p q l r ≫ r.ι = l.ι ≫ (e.app a' b' c').hom := by
  apply l.hom_ext
  · simp only [Category.assoc, forward, IsPushout.inl_desc_assoc, PushoutObjObj.inl_ι,
      ← map_comp, last, PushoutObjObj.inl_ι_assoc]
  · rw [← Category.assoc]
    rw [forward, IsPushout.inr_desc, PushoutObjObj.inr_ι_assoc]
    apply ((G.flip.obj c').map_isPushout p.isPushout).hom_ext
    · simp only [Category.assoc, inner, IsPushout.inl_desc_assoc, PushoutObjObj.inl_ι, ← map_comp,
        PushoutObjObj.inr_ι]
      change _ = _ ≫ (G.flip.obj c').map p.ι ≫ _
      rw [← Category.assoc, ← map_comp, p.inl_ι, flip_obj_map, middle]
    · simp only [Category.assoc, inner, IsPushout.inr_desc_assoc, PushoutObjObj.inr_ι]
      change _ = _ ≫ (G.flip.obj c').map p.ι ≫ _
      rw [← Category.assoc, ← map_comp, p.inr_ι, flip_obj_map, first]

variable [PreservesColimit (span ((H.flip.map h).app b) ((H.flip.obj c).map g)) (K.flip.flip.obj a)]
  [PreservesColimit (span ((H.flip.map h).app b) ((H.flip.obj c).map g)) (K.flip.flip.obj a')]

private def backward : r.pt ⟶ l.pt :=
  e.reverse.forward q.flip p.flip r.flip l.flip


/-- The isomorphism of Leibniz products induced by the comparison on objects. -/
def leibnizIso : Arrow.mk l.ι ≅ Arrow.mk r.ι := by
  refine Arrow.isoMk (Iso.mk (e.forward p q l r) (e.backward p q l r) ?_ ?_)
    (e.app a' b' c') (e.comm p q l r)
  case' refine_1 =>
    change _ = 𝟙 l.pt
    apply l.hom_ext
    case' hᵣ => apply ((G.flip.obj c').map_isPushout p.isPushout).hom_ext
  case' refine_2 =>
    change _ = 𝟙 r.pt
    apply r.hom_ext
    case' hₗ => apply ((K.flip.flip.obj a').map_isPushout q.flip.isPushout).hom_ext
  all_goals
    unfold backward forward inner
    repeat first
      | erw [IsPushout.inl_desc_assoc] | erw [IsPushout.inr_desc_assoc]
      | erw [IsPushout.inl_desc] | erw [IsPushout.inr_desc] | erw [Category.assoc]
    simp only [reverse, Iso.symm_hom, PushoutObjObj.flip_inl, PushoutObjObj.flip_inr,
      Category.comp_id]
    first | erw [Iso.hom_inv_id_assoc] | erw [Iso.inv_hom_id_assoc]
  all_goals rfl

end ProductComparison

end CategoryTheory.Functor
