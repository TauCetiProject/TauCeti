/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.Category.Ring.Under.Limits
import TauCeti.CategoryTheory.Comma.Under.Pushout

/-!
# Flat base change of ring pullbacks

Flat base change preserves pullbacks of commutative rings. The three base-changed
rings can be any chosen pushouts over the upper-left ring.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.IsPullback

universe u

/-- Pushing out the three other corners of a ring pullback along a flat map from
the upper-left corner yields a pullback, provided the indicated maps commute. -/
theorem of_isPushout_of_flat {A B C D A' B' C' D' : CommRingCat.{u}}
    {i : A ⟶ B} {j : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D} (h : IsPullback i j f g)
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {d : D ⟶ D'}
    {i' : A' ⟶ B'} {j' : A' ⟶ C'} {f' : B' ⟶ D'} {g' : C' ⟶ D'}
    (ha : a.hom.Flat) (hiP : IsPushout i a b i') (hjP : IsPushout j a c j')
    (hdP : IsPushout (i ≫ f) a d (i' ≫ f'))
    (hf₀ : b ≫ f' = f ≫ d) (hg₀ : c ≫ g' = g ≫ d) (hw : i' ≫ f' = j' ≫ g') :
    IsPullback i' j' f' g' := by
  have haP : IsPushout (𝟙 A) a a (𝟙 A') := IsPushout.of_id_fst
  -- Lift the original square to rings under `A`, where flat base change preserves limits.
  let ii : Under.mk (𝟙 A) ⟶ Under.mk i := Under.homMk i
  let jj : Under.mk (𝟙 A) ⟶ Under.mk j := Under.homMk j
  let ff : Under.mk i ⟶ Under.mk (i ≫ f) := Under.homMk f
  let gg : Under.mk j ⟶ Under.mk (i ≫ f) := Under.homMk g h.w.symm
  have hu : IsPullback ii jj ff gg :=
    IsPullback.of_map (Under.forget A) (by apply Under.UnderMorphism.ext; exact h.w) h
  let F := Under.pushout a ⋙ Under.forget A'
  have : PreservesFiniteLimits (Under.pushout a) :=
    CommRingCat.Under.preservesFiniteLimits_of_flat a ha
  have hm := hu.map F
  -- Transport the mapped square to the chosen pushouts.
  exact hm.of_iso haP.isoPushout.symm hiP.isoPushout.symm hjP.isoPushout.symm
    hdP.isoPushout.symm
    (Under.pushout_map_right_isoPushout_inv ii haP hiP i' hiP.w.symm (by simp))
    (Under.pushout_map_right_isoPushout_inv jj haP hjP j' hjP.w.symm (by simp))
    (Under.pushout_map_right_isoPushout_inv ff hiP hdP f' hf₀ rfl)
    (Under.pushout_map_right_isoPushout_inv gg hjP hdP g' hg₀ hw.symm)

end CategoryTheory.IsPullback
