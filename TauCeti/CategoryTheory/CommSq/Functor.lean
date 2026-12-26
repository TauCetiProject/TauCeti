/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Iso

/-!
# Pasting naturality squares through a functor

Let `F : C ⥤ D` be a functor. A morphism `U : K ⟶ F.obj L` of `D`, read through isomorphisms
`e : K ≅ A` on the source and composed with the image `F.map (c ≫ d)` on the target, gives the
morphism `e.inv ≫ U ≫ F.map (c ≫ d) : A ⟶ F.obj B`. This file shows that such composites are
natural whenever their four factors are: the commutative squares of `e`, `U`, `c` and `d` paste to
a commutative square of the composites.

## Main results

* `CategoryTheory.Iso.inv_comp_comp_map_comp_naturality`: the pasted square commutes.
-/

public section

namespace CategoryTheory.Iso

variable {C D : Type*} [Category* C] [Category* D]

/-- **Pasting four naturality squares through a functor.** If the squares formed by the
isomorphisms `e`, `e'` with `p₁` and `p`, by `U`, `U'` with `p₁` and `F.map p₂`, by `c`, `c'` with
`p₂` and `p₃`, and by `d`, `d'` with `p₃` and `q` commute, then so does the square formed by the
composites `e.inv ≫ U ≫ F.map (c ≫ d)` and `e'.inv ≫ U' ≫ F.map (c' ≫ d')` with `p` and
`F.map q`. -/
theorem inv_comp_comp_map_comp_naturality (F : C ⥤ D) {A A' K K' : D} {L L' M M' B B' : C}
    {e : K ≅ A} {e' : K' ≅ A'} {U : K ⟶ F.obj L} {U' : K' ⟶ F.obj L'} {c : L ⟶ M}
    {c' : L' ⟶ M'} {d : M ⟶ B} {d' : M' ⟶ B'} {p : A ⟶ A'} {p₁ : K ⟶ K'} {p₂ : L ⟶ L'}
    {p₃ : M ⟶ M'} {q : B ⟶ B'} (he : p₁ ≫ e'.hom = e.hom ≫ p) (hU : p₁ ≫ U' = U ≫ F.map p₂)
    (hc : p₂ ≫ c' = c ≫ p₃) (hd : p₃ ≫ d' = d ≫ q) :
    p ≫ e'.inv ≫ U' ≫ F.map (c' ≫ d') = (e.inv ≫ U ≫ F.map (c ≫ d)) ≫ F.map q := by
  rw [← cancel_epi e.hom, reassoc_of% he.symm, hom_inv_id_assoc, reassoc_of% hU,
    ← F.map_comp, reassoc_of% hc, hd]
  simp

end CategoryTheory.Iso
