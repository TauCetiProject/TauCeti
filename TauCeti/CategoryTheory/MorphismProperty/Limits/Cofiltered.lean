/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.CategoryTheory.Filtered.Basic

/-! # Common stages for base-change-stable morphism properties -/

public section

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type*} [Category* C] {P : MorphismProperty C} {X Y W W' : C}

/-- A property stable under base change along `e` passes to the iterated pullback along `e`. -/
theorem pullback_snd_of_comp_eq_of_stableAlong (f : X ⟶ Y) (k : W ⟶ Y) (e : W' ⟶ W)
    {a : W' ⟶ Y} [HasPullback f k] [HasPullback f a] [P.IsStableUnderBaseChangeAlong e]
    (hfac : e ≫ k = a) (h : P (pullback.snd f k)) : P (pullback.snd f a) := by
  subst hfac
  exact IsStableUnderBaseChangeAlong.of_isPullback
    ((IsPullback.of_hasPullback f (e ≫ k)).of_right' (.of_hasPullback f k)) h

/-- If two properties stable under base change along transitions of a cofiltered diagram each
hold for the base change of `q` to some later stage, then they hold at a common later stage. -/
theorem exists_inf_pullback_snd_of_cofiltered {C : Type*} [Category* C]
    {I : Type*} [Category* I] [IsCofilteredOrEmpty I] {D : I ⥤ C} {i : I} {Y : C}
    (q : Y ⟶ D.obj i) [∀ {j : I} (a : j ⟶ i), HasPullback q (D.map a)]
    {P Q : MorphismProperty C}
    (hPbc : ∀ {j k : I} (b : k ⟶ j), P.IsStableUnderBaseChangeAlong (D.map b))
    (hQbc : ∀ {j k : I} (b : k ⟶ j), Q.IsStableUnderBaseChangeAlong (D.map b))
    (hP : ∃ (j : I) (a : j ⟶ i), P (pullback.snd q (D.map a)))
    (hQ : ∃ (j : I) (a : j ⟶ i), Q (pullback.snd q (D.map a))) :
    ∃ (j : I) (a : j ⟶ i), (P ⊓ Q) (pullback.snd q (D.map a)) := by
  have hstage (R : MorphismProperty C)
      (hRbc : ∀ {j k : I} (b : k ⟶ j), R.IsStableUnderBaseChangeAlong (D.map b))
      {j k : I} {a : j ⟶ i} (b : k ⟶ j) (hR : R (pullback.snd q (D.map a))) :
      R (pullback.snd q (D.map (b ≫ a))) := by
    have := hRbc b
    exact pullback_snd_of_comp_eq_of_stableAlong q (D.map a) (D.map b) (D.map_comp b a).symm hR
  exact IsCofiltered.exists_and_of_stable (hstage P hPbc) (hstage Q hQbc) hP hQ


end CategoryTheory.MorphismProperty
