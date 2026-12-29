/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action

/-!
# The orbit relation of a groupoid action

Let a groupoid `C` act on a map `p : X → C` (`TauCeti.GroupoidAction C p`). Two points of `X` are
in the same orbit when an arrow carries one to the other
(`TauCeti.GroupoidAction.orbitSetoid p`). The orbit space is the quotient by this relation.

## Main definitions

* `TauCeti.GroupoidAction.orbitSetoid p`: the orbit relation of a groupoid action.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.3.
-/

public section

open CategoryTheory

namespace TauCeti

namespace GroupoidAction

variable {C : Type*} [Category C] [IsGroupoid C] {X : Type*}

/-- The **orbit relation** of an action of a groupoid on `p : X → C`: two points are related when
an arrow carries the first to the second. -/
def orbitSetoid (p : X → C) [GroupoidAction C p] : Setoid X where
  r x y := ∃ (g : Quiver.Total C) (h : g.left = p x), act g x h = y
  iseqv :=
    { refl := fun x ↦ ⟨⟨p x, p x, 𝟙 (p x)⟩, rfl, act_unit x⟩
      symm := by
        rintro x _ ⟨g, h, rfl⟩
        exact ⟨⟨g.right, g.left, inv g.hom⟩, (p_act g x h).symm,
          g.act_inv_act x h⟩
      trans := by
        rintro x _ _ ⟨g, hg, rfl⟩ ⟨k, hk, rfl⟩
        have hgk : g.right = k.left := (p_act g x hg).symm.trans hk.symm
        exact ⟨g.comp k hgk, (Quiver.Total.comp_left g k hgk).trans hg, act_comp g k x hg hgk⟩ }

variable {p : X → C} [GroupoidAction C p]

/-- Two points are in the same orbit exactly when an arrow carries one to the other. -/
theorem orbitSetoid_iff {x y : X} :
    orbitSetoid p x y ↔ ∃ (g : Quiver.Total C) (h : g.left = p x), act g x h = y :=
  Iff.rfl

end GroupoidAction

end TauCeti
