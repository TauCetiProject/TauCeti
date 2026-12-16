/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic

/-!
# Actions of a trivial monoid

When the monoid `G` is a subsingleton, the trivial group being the case of interest, an action of
`G` on an object `X` carries no information: its only element `1` acts by the identity of `X`
(`CategoryTheory.Action.ρ_eq_one_of_subsingleton`). Every morphism of underlying objects is then
equivariant, and every object carries the trivial action `CategoryTheory.Action.trivial`, so the
forgetful functor `Action V G ⥤ V` is an equivalence of categories
(`CategoryTheory.Action.isEquivalence_forget_of_subsingleton`).

This identifies, for instance, the finite-dimensional representations of the trivial group with
the finite-dimensional vector spaces, and with it the representation ring of the trivial group with
the Grothendieck group of finite-dimensional vector spaces.

## Main statements

* `CategoryTheory.Action.ρ_eq_one_of_subsingleton`: a subsingleton monoid acts by the identity.
* `CategoryTheory.Action.isEquivalence_forget_of_subsingleton`: for a subsingleton monoid the
  forgetful functor `Action V G ⥤ V` is an equivalence.
-/

public section

open CategoryTheory

namespace CategoryTheory.Action

variable {V : Type*} [Category* V] {G : Type*} [Monoid G] [Subsingleton G]

/-- **A subsingleton monoid acts by the identity**: its only element is `1`. -/
theorem ρ_eq_one_of_subsingleton (X : Action V G) (g : G) : X.ρ g = 1 := by
  rw [Subsingleton.elim g 1, map_one]

/-- For a subsingleton monoid every morphism of underlying objects is equivariant, so the forgetful
functor is full. -/
instance full_forget_of_subsingleton : (Action.forget V G).Full where
  map_surjective {X Y} f := ⟨⟨f, fun g => by simp [ρ_eq_one_of_subsingleton]⟩, rfl⟩

/-- For a subsingleton monoid every object is the underlying object of its trivial action, so the
forgetful functor is essentially surjective. -/
instance essSurj_forget_of_subsingleton : (Action.forget V G).EssSurj where
  mem_essImage Y := ⟨Action.trivial G Y, ⟨Iso.refl _⟩⟩

/-- **For a subsingleton monoid the forgetful functor `Action V G ⥤ V` is an equivalence of
categories**: it is faithful, full and essentially surjective. -/
instance isEquivalence_forget_of_subsingleton : (Action.forget V G).IsEquivalence where

end CategoryTheory.Action
