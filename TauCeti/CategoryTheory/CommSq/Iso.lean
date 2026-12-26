/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Iso

/-!
# Pasting naturality squares through the inverse of an isomorphism

A morphism `U : K ⟶ L`, read through an isomorphism `e : K ≅ A` on the source and composed with a
morphism `b : L ⟶ B` on the target, gives the morphism `e.inv ≫ U ≫ b : A ⟶ B`. This file shows
that such composites are natural whenever their three factors are: the commutative squares of `e`,
`U` and `b` paste to a commutative square of the composites.

## Main results

* `CategoryTheory.Iso.inv_comp_comp_naturality`: the pasted square commutes.
-/

public section

namespace CategoryTheory.Iso

variable {C : Type*} [Category* C]

/-- **Pasting three naturality squares through the inverse of an isomorphism.** If the squares
formed by the isomorphisms `e`, `e'` with `p₁` and `p`, by `U`, `U'` with `p₁` and `r`, and by `b`,
`b'` with `r` and `q` commute, then so does the square formed by the composites `e.inv ≫ U ≫ b` and
`e'.inv ≫ U' ≫ b'` with `p` and `q`. -/
theorem inv_comp_comp_naturality {A A' K K' L L' B B' : C} (e : K ≅ A) {e' : K' ≅ A'}
    {U : K ⟶ L} {U' : K' ⟶ L'} {b : L ⟶ B} {b' : L' ⟶ B'} {p : A ⟶ A'} {p₁ : K ⟶ K'}
    {r : L ⟶ L'} {q : B ⟶ B'} (he : p₁ ≫ e'.hom = e.hom ≫ p) (hU : p₁ ≫ U' = U ≫ r)
    (hb : r ≫ b' = b ≫ q) :
    p ≫ e'.inv ≫ U' ≫ b' = (e.inv ≫ U ≫ b) ≫ q := by
  rw [← cancel_epi e.hom, reassoc_of% he.symm, hom_inv_id_assoc, reassoc_of% hU, hb]
  simp

end CategoryTheory.Iso
