/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.IsLimit
import TauCeti.CategoryTheory.Comma.Arrow.MapArrow

/-!
# Colimits of categories detected on arrows

Let `c` be a cocone over a diagram `D` of categories. We show that `c` is a colimit cocone if every
arrow of `c.pt` has a lift to an arrow of a stage which maps to all its other lifts, and every
composable pair of arrows of `c.pt` has a lift to a composable pair of a stage. The index category
is arbitrary. For a filtered index category there is a criterion without composable pairs, which is
`CategoryTheory.Cat.nonempty_isColimit_of_arrow`.

## Main results

* `CategoryTheory.Cat.nonempty_isColimit_of_exists_lift`: the criterion.
-/

public section

open CategoryTheory Limits

universe v u w' w

namespace CategoryTheory

/-- **Colimits of categories are detected on arrows.** Let `c` be a cocone over a diagram `D` of
categories. Assume that every arrow of `c.pt` is the image of an arrow `g` of a stage, such that
every other arrow of a stage with the same image is the image of `g` under a transition functor, and
that every composable pair of arrows of `c.pt` is the image of a composable pair of a stage. Then
`c` is a colimit cocone. -/
theorem Cat.nonempty_isColimit_of_exists_lift {J : Type w} [Category.{w'} J] {D : J ⥤ Cat.{v, u}}
    {c : Cocone D}
    (hinit : ∀ f : Arrow c.pt, ∃ (j : J) (g : Arrow (D.obj j)),
      (c.ι.app j).toFunctor.mapArrow.obj g = f ∧
        ∀ (k : J) (g' : Arrow (D.obj k)), (c.ι.app k).toFunctor.mapArrow.obj g' = f →
          ∃ t : j ⟶ k, (D.map t).toFunctor.mapArrow.obj g = g')
    (hcomp : ∀ {X Y Z : c.pt} (f : X ⟶ Y) (g : Y ⟶ Z), ∃ (j : J) (x y z : D.obj j) (f' : x ⟶ y)
      (g' : y ⟶ z), (c.ι.app j).toFunctor.mapArrow.obj (.mk f') = .mk f ∧
        (c.ι.app j).toFunctor.mapArrow.obj (.mk g') = .mk g) :
    Nonempty (IsColimit c) := by
  choose j₀ g₀ h₀ t₀ using hinit
  have hmap {A B B' : Cat.{v, u}} (F : A ⟶ B) (G : B ⟶ B') (g : Arrow A) :
      (F ≫ G).toFunctor.mapArrow.obj g =
        G.toFunctor.mapArrow.obj (F.toFunctor.mapArrow.obj g) := by
    simp only [Cat.Hom.comp_toFunctor, Functor.mapArrow_obj, Functor.comp_map, Arrow.mk_hom]
  have hnat (s : Cocone D) {j k : J} (t : j ⟶ k) (g : Arrow (D.obj j)) :
      (s.ι.app k).toFunctor.mapArrow.obj ((D.map t).toFunctor.mapArrow.obj g) =
        (s.ι.app j).toFunctor.mapArrow.obj g := by rw [← hmap, s.w]
  have key (s : Cocone D) : ∃ G : c.pt ⥤ s.pt, ∀ (k : J) (g : Arrow (D.obj k)),
      G.mapArrow.obj ((c.ι.app k).toFunctor.mapArrow.obj g) =
        (s.ι.app k).toFunctor.mapArrow.obj g := by
    let φ (f : Arrow c.pt) : Arrow s.pt := (s.ι.app (j₀ f)).toFunctor.mapArrow.obj (g₀ f)
    have hφ (k : J) (g : Arrow (D.obj k)) :
        φ ((c.ι.app k).toFunctor.mapArrow.obj g) = (s.ι.app k).toFunctor.mapArrow.obj g := by
      obtain ⟨t, ht⟩ := t₀ _ k g rfl
      exact (hnat s t _).symm.trans (congrArg _ ht)
    have hφid (k : J) (x : D.obj k) : φ (.mk (𝟙 ((c.ι.app k).toFunctor.obj x))) =
        .mk (𝟙 ((s.ι.app k).toFunctor.obj x)) := by
      simpa using hφ k (.mk (𝟙 x))
    have hobj (k : J) (x : D.obj k) : (φ (.mk (𝟙 ((c.ι.app k).toFunctor.obj x)))).left =
        (s.ι.app k).toFunctor.obj x := by simp only [hφid, Arrow.mk_left]
    refine (Arrow.exists_functor_mapArrow_obj_eq φ (fun X ↦ (φ (.mk (𝟙 X))).left) (fun X ↦ ?_)
      (fun f ↦ ?_) (fun f ↦ ?_) fun f g f' g' hf hg ↦ ?_).imp
        fun G hG k g ↦ (hG _).trans (hφ k g)
    · obtain ⟨j, x, rfl⟩ : ∃ (j : J) (x : D.obj j), (c.ι.app j).toFunctor.obj x = X :=
        ⟨_, _, by simpa only [Functor.mapArrow_obj, Arrow.mk_left] using
          congr(($(h₀ (.mk (𝟙 X)))).left)⟩
      rw [hobj, hφid]
    · rw [← h₀ f, hφ]
      simpa only [Functor.mapArrow_obj, Arrow.mk_left] using (hobj _ _).symm
    · rw [← h₀ f, hφ]
      simpa only [Functor.mapArrow_obj, Arrow.mk_right] using (hobj _ _).symm
    · obtain ⟨j, x, y, z, a, b, ha, hb⟩ := hcomp f g
      rw [← Arrow.mk_comp_congr (hφ j (.mk a) |>.symm.trans (ha ▸ hf))
        (hφ j (.mk b) |>.symm.trans (hb ▸ hg)), ← Arrow.mk_comp_congr ha hb]
      simpa using hφ j (.mk (a ≫ b))
  choose G hG using key
  refine ⟨⟨fun s ↦ (G s).toCatHom, fun s k ↦ ?_, fun s m hm ↦ ?_⟩⟩
  · refine Cat.ext (Arrow.functor_ext fun _ _ f ↦ ?_)
    rw [hmap, Functor.toCatHom_toFunctor, hG]
  · refine Cat.ext (Arrow.functor_ext fun _ _ f ↦ ?_)
    rw [← h₀ (.mk f), ← hmap, hm, Functor.toCatHom_toFunctor, hG]

end CategoryTheory
