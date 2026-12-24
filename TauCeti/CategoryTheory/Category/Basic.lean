/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Basic

/-!
# Associativity with named composites

When a comparison map depends on a chosen composite and a proof of its factorization,
associativity supplies the fourth factorization from the other three.
Equality of composites over an intermediate object also implies equality after composing
to the base. Precomposing both sides of an equality of composites with the same morphism preserves
it.
-/

public section

namespace CategoryTheory.Category

/-- If `fg` and `gh` name the adjacent composites of three arrows, then a composite of
`fg` with `h` is also a composite of `f` with `gh`. -/
lemma comp_eq_of_comp_eq {C : Type*} [Category C] {W X Y Z : C}
    {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {fg : W ⟶ Y} {gh : X ⟶ Z} {fgh : W ⟶ Z}
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) : f ≫ gh = fgh := by
  rw [← hgh, ← assoc, hfg, hfgh]

/-- An equality of composites remains valid after composing with the next map of a tower. -/
theorem comp_eq_of_comp_eq_comp {C : Type*} [Category C] {A B S' T S : C}
    {r : S' ⟶ T} {q : T ⟶ S} {p : S' ⟶ S} {c : A ⟶ S'} {x : A ⟶ B}
    {f : B ⟶ S'} (hq : r ≫ q = p) (h : c ≫ r = x ≫ f ≫ r) :
    c ≫ p = x ≫ f ≫ p := by
  simpa only [assoc, hq] using congrArg (fun z ↦ z ≫ q) h

/-- An equality of composites remains valid after composing the first factors with the same
morphism. -/
theorem comp_comp_eq_of_eq {C : Type*} [Category C] {T' T Y Z U : C} (g : T' ⟶ T) {a : T ⟶ Y}
    {b : T ⟶ Z} {f : Y ⟶ U} {f' : Z ⟶ U} (h : a ≫ f = b ≫ f') : (g ≫ a) ≫ f = (g ≫ b) ≫ f' := by
  rw [assoc, h, assoc]

end CategoryTheory.Category
