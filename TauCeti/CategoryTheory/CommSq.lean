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

`CategoryTheory.CommSq.comp_eq_comp_of_epi` compares retractions across a commuting
square whose top arrow is an epimorphism.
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

variable {P X Y Z S : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {g₁ : X ⟶ Z}
  {g₂ : Y ⟶ Z} {fX : X ⟶ S} {fY : Y ⟶ S} {fZ : Z ⟶ S} {fP : P ⟶ S}

/-- In a commutative square over a cospan `X ⟶ Z ⟵ Y` lying over `S`, the second projection is a
morphism over `S` whenever the first one is. -/
theorem snd_comp_eq_of_fst_comp_eq (h : CommSq p₁ p₂ g₁ g₂) (hg₁ : g₁ ≫ fZ = fX)
    (hg₂ : g₂ ≫ fZ = fY) (hp₁ : p₁ ≫ fX = fP) : p₂ ≫ fY = fP := by
  rw [← hp₁, ← hg₁, ← hg₂, h.w_assoc]

/-- If `t` is epi, the square commutes, and `z` and `z'` retract `t ≫ r.hom` and
`t' ≫ r'.hom` respectively, then `(r'.symm ≪≫ p.symm ≪≫ r).hom ≫ z = z' ≫ e.hom`. -/
theorem comp_eq_comp_of_epi {A : Type*} [Category* A]
    {X X' Y Y' Z Z' : A} {t : X ⟶ Y} [Epi t] {t' : X' ⟶ Y'} {p : Y ≅ Y'} {e : X' ≅ X}
    (hp : CommSq t e.inv p.hom t') (r : Y ≅ Z) (r' : Y' ≅ Z') (z : Z ⟶ X) (z' : Z' ⟶ X')
    (h : t ≫ r.hom ≫ z = 𝟙 X) (h' : t' ≫ r'.hom ≫ z' = 𝟙 X') :
    (r'.symm ≪≫ p.symm ≪≫ r).hom ≫ z = z' ≫ e.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← cancel_epi t, h, reassoc_of% hp.w, reassoc_of% h',
    Iso.inv_hom_id]

end CategoryTheory.CommSq
