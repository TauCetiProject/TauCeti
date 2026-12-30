/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# The braid lemma

Three long exact sequences which share every third term form a braid with a fourth sequence, and the
fourth sequence is exact as well. The example to have in mind is a triple `B ⊆ A ⊆ X` of spaces: the
three pairs `(A, B)`, `(X, B)` and `(X, A)` have the long exact sequences

```text
Hᵢ(A) ----> Hᵢ(A, B) --> Hⱼ(B) ----> Hⱼ(A) ----> Hⱼ(A, B)
  |            |           ‖            |            |
Hᵢ(X) ----> Hᵢ(X, B) --> Hⱼ(B) ----> Hⱼ(X) ----> Hⱼ(X, B)
  ‖            |           |            ‖            |
Hᵢ(X) ----> Hᵢ(X, A) --> Hⱼ(A) ----> Hⱼ(X) ----> Hⱼ(X, A)
```

and the fourth one is the sequence of the triple

`Hᵢ(A, B) ⟶ Hᵢ(X, B) ⟶ Hᵢ(X, A) ⟶ Hⱼ(A, B) ⟶ Hⱼ(X, B)`,

whose connecting map is `Hᵢ(X, A) ⟶ Hⱼ(A) ⟶ Hⱼ(A, B)`.

This file proves exactness of the fourth sequence in an abelian category at its three kinds of
terms, from the part of the braid that is used:
`CategoryTheory.Abelian.exact_of_braid` at `Hᵢ(X, B)`,
`CategoryTheory.Abelian.exact_comp_right_of_braid` at `Hᵢ(X, A)` and
`CategoryTheory.Abelian.exact_comp_left_of_braid` at `Hⱼ(A, B)`. The objects in the statements are
named after this example, with a prime in degree `j`: `P` is a pair and `X`, `A`, `B` are spaces.
The first statement is its own dual, and the other two are dual to each other, so the lemmas also
apply to cohomology.

## References

* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter I, Section 10.
-/

public section

namespace CategoryTheory.Abelian

open Limits ComposableArrows

variable {C : Type*} [Category* C] [Abelian C]

/-- Exactness of `X ⟶ Y ⟶ Z` by generalized elements of `Y`, which are lifted after refinement. -/
private lemma exact_mk₂_iff {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (mk₂ f g).Exact ↔ f ≫ g = 0 ∧ ∀ ⦃W : C⦄ (t : W ⟶ Y), t ≫ g = 0 →
      ∃ (W' : C) (π : W' ⟶ W) (_ : Epi π) (s : W' ⟶ X), π ≫ t = s ≫ f := by
  refine ⟨fun h ↦ ⟨h.toIsComplex.zero 0, fun W t ht ↦ ?_⟩, fun ⟨w, h⟩ ↦ exact₂_mk _ w ?_⟩
  · exact (h.exact 0).exact_up_to_refinements t ht
  · exact (ShortComplex.exact_iff_exact_up_to_refinements _).2 h

/-- **The braid lemma at the first kind of term.** In a commutative diagram

```text
A ---w--> P₁
|z        |g
X ---x--> P₂ --b--> B'
‖         |f        |c
X ---y--> P₃ --d--> A'
```

let `a : P₁ ⟶ B'` be the composite of `g` and `b`. If `P₁ ⟶ B' ⟶ A'`, `X ⟶ P₂ ⟶ B'` and
`A ⟶ X ⟶ P₃` are exact and `g ≫ f = 0`, then `P₁ ⟶ P₂ ⟶ P₃` is exact. -/
theorem exact_of_braid {A X P₁ P₂ P₃ A' B' : C} {g : P₁ ⟶ P₂} {f : P₂ ⟶ P₃} {w : A ⟶ P₁}
    {z : A ⟶ X} {x : X ⟶ P₂} {y : X ⟶ P₃} {a : P₁ ⟶ B'} {b : P₂ ⟶ B'} {c : B' ⟶ A'} {d : P₃ ⟶ A'}
    (hgf : g ≫ f = 0) (hw : w ≫ g = z ≫ x) (hx : x ≫ f = y) (ha : g ≫ b = a) (hf : f ≫ d = b ≫ c)
    (h₁ : (mk₂ a c).Exact) (h₂ : (mk₂ x b).Exact) (h₃ : (mk₂ z y).Exact) : (mk₂ g f).Exact := by
  rw [exact_mk₂_iff] at *
  refine ⟨hgf, fun W t ht ↦ ?_⟩
  -- `t : W ⟶ P₂` is, up to refinement, the image of `p : P₁` plus that of `s : X`, and `s` comes
  -- from `A`.
  obtain ⟨W₁, π₁, _, p, hp⟩ := h₁.2 (t ≫ b) (by simp [← hf, reassoc_of% ht])
  obtain ⟨W₂, π₂, _, s, hs⟩ := h₂.2 (π₁ ≫ t - p ≫ g) (by simp [hp, ha])
  obtain ⟨W₃, π₃, _, r, hr⟩ := h₃.2 s (by rw [← hx, ← reassoc_of% hs]; simp [ht, hgf])
  refine ⟨W₃, π₃ ≫ π₂ ≫ π₁, inferInstance, π₃ ≫ π₂ ≫ p + r ≫ w, ?_⟩
  have := π₃ ≫= hs
  rw [reassoc_of% hr, ← hw] at this
  simp only [Preadditive.comp_sub, Preadditive.add_comp, Category.assoc] at this ⊢
  rw [← this, add_sub_cancel]

/-- **The braid lemma at the second kind of term.** In a commutative diagram

```text
X ---x--> P₂ --b--> B' --k--> X'
‖         |f        |c        ‖
X ---y--> P₃ --d--> A' --l--> X'
                    |v
                    P₁'
```

let the row `X ⟶ P₃ ⟶ A'` be exact with `d ≫ l = 0`, and let `P₂ ⟶ B' ⟶ X'` and `B' ⟶ A' ⟶ P₁'` be
exact. Then `P₂ ⟶ P₃ ⟶ P₁'`, with second map `d ≫ v`, is exact. -/
theorem exact_comp_right_of_braid {X P₂ P₃ A' B' X' P₁' : C} {f : P₂ ⟶ P₃} {x : X ⟶ P₂}
    {y : X ⟶ P₃} {b : P₂ ⟶ B'} {c : B' ⟶ A'} {d : P₃ ⟶ A'} {k : B' ⟶ X'} {l : A' ⟶ X'}
    {v : A' ⟶ P₁'} (hx : x ≫ f = y) (hf : f ≫ d = b ≫ c) (hc : c ≫ l = k) (hd : d ≫ l = 0)
    (h₁ : (mk₂ c v).Exact) (h₂ : (mk₂ b k).Exact) (h₃ : (mk₂ y d).Exact) :
    (mk₂ f (d ≫ v)).Exact := by
  rw [exact_mk₂_iff] at *
  refine ⟨by rw [reassoc_of% hf, h₁.1, comp_zero], fun W t ht ↦ ?_⟩
  -- `t : W ⟶ P₃` is, up to refinement, the image of `p : P₂` plus that of `r : X`.
  obtain ⟨W₁, π₁, _, s, hs⟩ := h₁.2 (t ≫ d) (by rw [Category.assoc, ht])
  obtain ⟨W₂, π₂, _, p, hp⟩ := h₂.2 s (by rw [← hc, ← reassoc_of% hs, hd, comp_zero, comp_zero])
  obtain ⟨W₃, π₃, _, r, hr⟩ := h₃.2 (π₂ ≫ π₁ ≫ t - p ≫ f) (by simp [hs, hf, reassoc_of% hp])
  refine ⟨W₃, π₃ ≫ π₂ ≫ π₁, inferInstance, π₃ ≫ p + r ≫ x, ?_⟩
  simp only [Preadditive.comp_sub, Preadditive.add_comp, Category.assoc] at hr ⊢
  rw [hx, ← hr, add_sub_cancel]

/-- **The braid lemma at the third kind of term**, the dual of `exact_comp_right_of_braid`. In a
commutative diagram

```text
P₃
|d
A' --v--> P₁' --a--> B''
|l        |g         ‖
X' --x--> P₂' --b--> B''
```

let the row `A' ⟶ P₁' ⟶ B''` be exact, and let `P₃ ⟶ A' ⟶ X'` and `B' ⟶ X' ⟶ P₂'` be exact for a map
`k : B' ⟶ X'` which is the composite of `l` and a map `c : B' ⟶ A'` with `c ≫ v = 0`. Then
`P₃ ⟶ P₁' ⟶ P₂'`, with first map `d ≫ v`, is exact. -/
theorem exact_comp_left_of_braid {P₃ A' B' X' P₁' P₂' B'' : C} {g : P₁' ⟶ P₂'} {d : P₃ ⟶ A'}
    {c : B' ⟶ A'} {k : B' ⟶ X'} {l : A' ⟶ X'} {v : A' ⟶ P₁'} {x : X' ⟶ P₂'} {a : P₁' ⟶ B''}
    {b : P₂' ⟶ B''} (ha : g ≫ b = a) (hv : v ≫ g = l ≫ x) (hc : c ≫ l = k) (hcv : c ≫ v = 0)
    (h₁ : (mk₂ d l).Exact) (h₂ : (mk₂ k x).Exact) (h₃ : (mk₂ v a).Exact) :
    (mk₂ (d ≫ v) g).Exact := by
  have op {P Q R : C} {p : P ⟶ Q} {q : Q ⟶ R} (h : (mk₂ p q).Exact) : (mk₂ q.op p.op).Exact :=
    (h.exact 0).op.exact_toComposableArrows
  have h := exact_comp_right_of_braid (congrArg Quiver.Hom.op ha) (congrArg Quiver.Hom.op hv)
    (congrArg Quiver.Hom.op hc) (congrArg Quiver.Hom.op hcv) (op h₁) (op h₂) (op h₃)
  exact (h.exact 0).unop.exact_toComposableArrows

end CategoryTheory.Abelian
