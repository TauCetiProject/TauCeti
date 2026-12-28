/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

/-!
# Upper bounds for triangulated functors on bounded objects

In `Functor.isLE_obj_of_heart_of_bounded`, a triangulated functor sending the source heart
into degrees at most `N` sends every bounded object in degrees at most `b` into degrees at
most `b + N`. This is the upper bound used in the proof of Scholze's Proposition 17.6
in *Étale cohomology of diamonds*.
-/

public section

open CategoryTheory Limits Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- If the triangulated functor `F` sends the heart of `t` into degrees at most `N` for `s`
and `X` lies in degrees `[a, b]` for `t`, then `F.obj X` lies in degrees at most `b + N` for `s`. -/
theorem isLE_obj_of_heart_of_bounded (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (t : TStructure C) (s : TStructure D) (N : ℤ)
    (h : ∀ X, t.heart X → s.IsLE (F.obj X) N)
    (X : C) (a b : ℤ) [t.IsGE X a] [t.IsLE X b] : s.IsLE (F.obj X) (b + N) := by
  have single (Y : C) (i : ℤ) [t.IsGE Y i] [t.IsLE Y i] : s.IsLE (F.obj Y) (i + N) := by
    have hY : t.heart (Y⟦i⟧) := (t.mem_heart_iff _).2
      ⟨t.isLE_shift Y i i 0 (add_zero i), t.isGE_shift Y i i 0 (add_zero i)⟩
    have hF : s.IsLE ((shiftFunctor C i ⋙ F).obj Y) N := h _ hY
    have hshift : s.IsLE (F.obj Y⟦i⟧) N := s.isLE_of_iso ((F.commShiftIso i).app Y) N
    exact s.isLE_of_shift _ _ i N (by omega)
  let c := min a b
  suffices H : ∀ n : ℤ, c ≤ n → ∀ Y : C, t.IsGE Y c → t.IsLE Y n →
      s.IsLE (F.obj Y) (n + N) by
    have := t.isGE_of_ge X c a (min_le_left _ _)
    exact H b (min_le_right _ _) X inferInstance inferInstance
  intro n hn
  -- The proof adapts the induction in `TStructure.le_le_le_of_heart_le` in `Bounded.lean`.
  -- Here the induction removes the top degree instead of the bottom degree.
  induction n, hn using Int.leInduction with
  | base => exact fun Y _ _ ↦ single Y c
  | succ n _ ih =>
    intro Y _ _
    have h₁ : s.IsLE (F.obj ((t.truncLT (n + 1)).obj Y)) (n + N) :=
      ih ((t.truncLT (n + 1)).obj Y) (t.isGE_truncLT_obj Y c _) (t.isLE_truncLT_obj Y _ n)
    have h₃ := single ((t.truncGE (n + 1)).obj Y) (n + 1)
    exact s.isLE₂ _ (F.map_distinguished _ (t.triangleLTGE_distinguished (n + 1) Y)) _
      (s.isLE_of_le (F.obj ((t.truncLT (n + 1)).obj Y)) (n + N) _ (by omega)) h₃

end CategoryTheory.Functor
