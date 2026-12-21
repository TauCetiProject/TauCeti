/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CommSq

/-!
# Commutative squares over a base object

If the cospan `X ⟶ Z ⟵ Y` of a commutative square lies over a base object `S`, then the two
projections out of the apex induce the same morphism to `S`.
The boundary of two vertically stacked squares also commutes when their composite sides
are given by equal morphisms. Conversely, the top square commutes when the boundary does and the
vertical sides of the bottom square are isomorphisms.

`CategoryTheory.CommSq.of_comp_eq_id_of_epi`: retractions of the top and bottom arrows of a
commutative square form a commutative square when the top arrow is an epimorphism.
-/

public section

namespace CategoryTheory.CommSq

variable {C : Type*} [Category* C]

/-- The boundary equation of two stacked squares with prescribed composite sides. -/
theorem vert_comp_w_of_eq {W W' Y Y' Z Z' : C}
    {r : W' ⟶ W} {t : Y' ⟶ Y} {s : Z' ⟶ Z}
    {a : W ⟶ Y} {d : Y ⟶ Z} {q : W ⟶ Z}
    {a' : W' ⟶ Y'} {d' : Y' ⟶ Z'} {q' : W' ⟶ Z'}
    (wa : r ≫ a = a' ≫ t) (wd : t ≫ d = d' ≫ s)
    (ha : a ≫ d = q) (ha' : a' ≫ d' = q') : r ≫ q = q' ≫ s := by
  rw [← ha, ← ha']
  exact ((CommSq.mk wa).vert_comp (CommSq.mk wd)).w

/-- The top square of two stacked squares commutes when the boundary does and the vertical sides
`d'` and `d` of the bottom square are isomorphisms, with prescribed composite sides. -/
theorem w_of_vert_comp_w_of_iso {W W' Y Y' Z Z' : C}
    {r : W' ⟶ W} {t : Y' ⟶ Y} {s : Z' ⟶ Z}
    {a : W ⟶ Y} (d : Y ≅ Z) {q : W ⟶ Z}
    {a' : W' ⟶ Y'} (d' : Y' ≅ Z') {q' : W' ⟶ Z'}
    (wd : d'.inv ≫ t ≫ d.hom = s) (ha : a ≫ d.hom = q) (ha' : a' ≫ d'.hom = q')
    (w : r ≫ q = q' ≫ s) : r ≫ a = a' ≫ t := by
  rw [← cancel_mono d.hom, Category.assoc, ha, w, ← ha', ← wd, Category.assoc,
    Iso.hom_inv_id_assoc, Category.assoc]

/-- Retractions `s` of `t` and `s'` of `t'` commute with the sides of a commutative square whose
top arrow `t` is an epimorphism. -/
theorem of_comp_eq_id_of_epi {X X' Y Y' : C} {t : X ⟶ Y} [Epi t] {a : X ⟶ X'} {b : Y ⟶ Y'}
    {t' : X' ⟶ Y'} (h : CommSq t a b t') {s : Y ⟶ X} {s' : Y' ⟶ X'} (hs : t ≫ s = 𝟙 X)
    (hs' : t' ≫ s' = 𝟙 X') : CommSq s b a s' :=
  ⟨by rw [← cancel_epi t, reassoc_of% hs, h.w_assoc, hs', Category.comp_id]⟩

variable {P X Y Z S : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {g₁ : X ⟶ Z}
  {g₂ : Y ⟶ Z} {fX : X ⟶ S} {fY : Y ⟶ S} {fZ : Z ⟶ S} {fP : P ⟶ S}

/-- In a commutative square over a cospan `X ⟶ Z ⟵ Y` lying over `S`, the second projection is a
morphism over `S` whenever the first one is. -/
theorem snd_comp_eq_of_fst_comp_eq (h : CommSq p₁ p₂ g₁ g₂) (hg₁ : g₁ ≫ fZ = fX)
    (hg₂ : g₂ ≫ fZ = fY) (hp₁ : p₁ ≫ fX = fP) : p₂ ≫ fY = fP := by
  rw [← hp₁, ← hg₁, ← hg₂, h.w_assoc]

end CategoryTheory.CommSq
