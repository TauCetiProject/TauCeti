/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Functors given by their action on arrows

A functor `G : C ⥤ D` is determined by the induced map `Arrow C → Arrow D`, by Mathlib's
`CategoryTheory.Arrow.functor_ext`. We show that conversely every map `Arrow C → Arrow D` which is
compatible with sources, targets, identities and composition comes from a functor. This constructs
functors without transport along equalities of objects.

## Main results

* `CategoryTheory.Arrow.mk_comp_congr`: composites of equal arrows are equal.
* `CategoryTheory.Arrow.exists_functor_mapArrow_obj_eq`: the existence of the functor.
-/

public section

namespace CategoryTheory.Arrow

/-- Composites of equal arrows are equal. -/
theorem mk_comp_congr {C : Type*} [Category* C] {X Y Z X' Y' Z' : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (hf : Arrow.mk f = Arrow.mk f')
    (hg : Arrow.mk g = Arrow.mk g') : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  cases hf
  cases hg
  rfl

/-- A map `φ` on arrows which lies over a map `obj` on objects, and is compatible with identities
and composition, is the action on arrows of a functor. The functor is unique by
`CategoryTheory.Arrow.functor_ext`. -/
theorem exists_functor_mapArrow_obj_eq {C D : Type*} [Category* C] [Category* D]
    (φ : Arrow C → Arrow D) (obj : C → D) (hid : ∀ X, φ (.mk (𝟙 X)) = .mk (𝟙 (obj X)))
    (hl : ∀ f, (φ f).left = obj f.left) (hr : ∀ f, (φ f).right = obj f.right)
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : obj X ⟶ obj Y) (g' : obj Y ⟶ obj Z),
      φ (.mk f) = .mk f' → φ (.mk g) = .mk g' → φ (.mk (f ≫ g)) = .mk (f' ≫ g')) :
    ∃ G : C ⥤ D, ∀ f, G.mapArrow.obj f = φ f := by
  have H (X Y : C) (f : X ⟶ Y) : ∃ f' : obj X ⟶ obj Y, φ (.mk f) = .mk f' := by
    have h₁ := hl (.mk f)
    have h₂ := hr (.mk f)
    generalize φ (.mk f) = a at h₁ h₂
    obtain ⟨A, B, a⟩ := a
    cases h₁
    cases h₂
    exact ⟨a, rfl⟩
  choose m hm using H
  exact ⟨{ obj
           map := m _ _
           map_id X := Arrow.mk_injective _ _ ((hm _ _ _).symm.trans (hid X))
           map_comp f g := Arrow.mk_injective _ _
             ((hm _ _ _).symm.trans (hcomp f g _ _ (hm _ _ f) (hm _ _ g))) },
    fun f ↦ by rw [Functor.mapArrow_obj, ← hm, Arrow.mk_eq]⟩

end CategoryTheory.Arrow
