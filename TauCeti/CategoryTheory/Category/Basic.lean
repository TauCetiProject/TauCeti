/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso

/-!
# Associativity with named composites

When a comparison map depends on a chosen composite and a proof of its factorization,
associativity supplies the fourth factorization from the other three.
Equality of composites over an intermediate object also implies equality after composing
to the base. Precomposing both sides of an equality of composites with the same morphism preserves
it. Composing with endomorphisms that are equal to identities does not change a morphism.
A factorization can be pasted to a commutative square after conjugating it by isomorphisms.
A morphism followed by a section and its retraction is unchanged.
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

/-- Composites with endomorphisms equal to identities. The hypotheses are equations, so that the
lemma applies by unification when the sources and targets agree only up to unfolding, as in the
composition coherence of a strong transformation whose naturality isomorphisms are identities. -/
lemma comp_eq_comp_comp_of_eq_id {C : Type*} [Category C] {A B : C} {i : A ⟶ A}
    {f g : A ⟶ B} {j k : B ⟶ B} (hi : i = 𝟙 A) (hj : j = 𝟙 B) (hk : k = 𝟙 B) (h : g = f) :
    i ≫ f = g ≫ j ≫ k := by
  simp [hi, hj, hk, h]

/-- Pasting of a commutative square `c ≫ b' = b ≫ c'` and a factorization `t = c' ≫ t₁ ≫ t₂`, where
the intermediate object `Z` of the factorization is replaced by an isomorphic one. -/
lemma comp_eq_comp_comp_of_iso {C : Type*} [Category* C] {X X' Y Y' Z Z' W W' : C}
    {c : X ⟶ Y} {c' : X' ⟶ Y'} {b : X ⟶ X'} {b' : Y ⟶ Y'} (hc : c ≫ b' = b ≫ c') (β : Z ≅ Z')
    {t : X' ⟶ W} {t₁ : Y' ⟶ Z} {t₂ : Z ⟶ W} (ht : t = c' ≫ t₁ ≫ t₂) (w : W ⟶ W') :
    b ≫ t ≫ w = c ≫ (b' ≫ t₁ ≫ β.hom) ≫ (β.inv ≫ t₂ ≫ w) := by
  simp [ht, reassoc_of% hc]

/-- If `s` is a section of `f`, a morphism `x` followed by `s` and then `f` is `x`. -/
lemma comp_comp_eq_of_comp_eq_id {C : Type*} [Category* C] {X Y Z : C} (x : X ⟶ Y)
    {s : Y ⟶ Z} {f : Z ⟶ Y} (h : s ≫ f = 𝟙 Y) : (x ≫ s) ≫ f = x := by
  rw [assoc, h, comp_id]

end CategoryTheory.Category
