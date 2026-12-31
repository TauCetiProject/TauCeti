/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Replacing the apex of a cartesian square by an isomorphic object

Mathlib's `CategoryTheory.IsPullback.of_iso` transports a cartesian square along isomorphisms of all
four corners. This file states the case in which only the apex changes.

## Main results

* `CategoryTheory.IsPullback.precomp_iso`: a cartesian square stays cartesian after precomposing its
  two projections with an isomorphism.
-/

public section

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category* C] {P P' X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
  {g : Y ⟶ Z}

/-- A cartesian square stays cartesian after precomposing its two projections with an
isomorphism. -/
theorem precomp_iso (h : IsPullback fst snd f g) (e : P' ≅ P) :
    IsPullback (e.hom ≫ fst) (e.hom ≫ snd) f g :=
  h.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

end CategoryTheory.IsPullback
