/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Shift.Basic

/-!
# Conjugating morphisms by isomorphisms with shifted objects

Let `C` be a category with a shift by `ℤ`, and let `D₁ : Y₁ ≅ X₁⟦d₁⟧` and `D₀ : Y₀ ≅ X₀⟦d₀⟧` be
isomorphisms with shifted objects. A morphism `r : X₁ ⟶ X₀` has the *shifted conjugate*
`Y₁ ⟶ Y₀⟦d₁ - d₀⟧`, the composite

`Y₁ ≅ X₁⟦d₁⟧ ⟶ X₀⟦d₁⟧ ≅ X₀⟦d₀⟧⟦d₁ - d₀⟧ ≅ Y₀⟦d₁ - d₀⟧`

of `D₁`, the shift of `r`, the isomorphism `shiftFunctorAdd'` and the shift of the inverse of
`D₀`. With `D₁` and `D₀` Poincaré dualities and `r` a pullback in cohomology, this is how an Umkehr
map is formed. This file proves its two compatibilities:

* `TauCeti.shiftedConjugate_comp_shift_map`: followed by the shift of a morphism `b` which the
  isomorphisms intertwine with a morphism `a`, the shifted conjugate of `r` is that of `r ≫ a`;
* `TauCeti.shiftedConjugate_comp_shift_shiftedConjugate`: the shifted conjugate of `p` followed by
  the shift of that of `q` is the shifted conjugate of `p ≫ q`, read through
  `Y₀⟦d₁ - d₀⟧⟦d₂ - d₁⟧ ≅ Y₀⟦d₂ - d₀⟧`, by the associativity of the shift isomorphisms
  (`CategoryTheory.shiftFunctorAdd'_assoc_hom_app`).
-/

public section

open CategoryTheory

namespace TauCeti

variable {C : Type*} [Category C] [HasShift C ℤ]

/-- **Shifted conjugates absorb intertwined morphisms.** If the isomorphisms `D₀' : Y₀' ≅ X₀'⟦d₀⟧`
and `D₀ : Y₀ ≅ X₀⟦d₀⟧` intertwine `a : X₀' ⟶ X₀` with `b : Y₀' ⟶ Y₀`, then the shifted conjugate
of `r` by `D₂` and `D₀'`, followed by the shift of `b` and any morphism `e`, is the shifted
conjugate of `r ≫ a` by `D₂` and `D₀` followed by `e`. -/
theorem shiftedConjugate_comp_shift_map {d₀ d₂ : ℤ} {Y₂ X₂ Y₀' X₀' Y₀ X₀ Z : C}
    (D₂ : Y₂ ≅ X₂⟦d₂⟧) (D₀' : Y₀' ≅ X₀'⟦d₀⟧) (D₀ : Y₀ ≅ X₀⟦d₀⟧) (r : X₂ ⟶ X₀') (a : X₀' ⟶ X₀)
    (b : Y₀' ⟶ Y₀) (hab : a⟦d₀⟧' ≫ D₀.inv = D₀'.inv ≫ b) (e : Y₀⟦d₂ - d₀⟧ ⟶ Z) :
    (D₂.hom ≫ r⟦d₂⟧' ≫ (shiftFunctorAdd' C d₀ (d₂ - d₀) d₂ (add_sub_cancel _ _)).hom.app X₀' ≫
        D₀'.inv⟦d₂ - d₀⟧') ≫ b⟦d₂ - d₀⟧' ≫ e =
    D₂.hom ≫ (r ≫ a)⟦d₂⟧' ≫ (shiftFunctorAdd' C d₀ (d₂ - d₀) d₂ (add_sub_cancel _ _)).hom.app X₀ ≫
      D₀.inv⟦d₂ - d₀⟧' ≫ e := by
  simp only [Category.assoc, Functor.map_comp]
  rw [← Functor.map_comp_assoc (shiftFunctor C (d₂ - d₀)) D₀'.inv b, ← hab,
    Functor.map_comp_assoc]
  congr 2
  exact ((shiftFunctorAdd' C d₀ (d₂ - d₀) d₂ (add_sub_cancel _ _)).hom.naturality_assoc a _).symm

/-- **Shifted conjugates compose.** The shifted conjugate of `p : X₂ ⟶ X₁` by `D₂` and `D₁`,
followed by the shift by `d₂ - d₁` of the shifted conjugate of `q : X₁ ⟶ X₀` by `D₁` and `D₀`, is
the shifted conjugate of `p ≫ q` by `D₂` and `D₀` followed by the isomorphism
`Y₀⟦d₂ - d₀⟧ ≅ Y₀⟦d₁ - d₀⟧⟦d₂ - d₁⟧` of `shiftFunctorAdd'`. -/
theorem shiftedConjugate_comp_shift_shiftedConjugate {d₀ d₁ d₂ : ℤ} {Y₂ X₂ Y₁ X₁ Y₀ X₀ : C}
    (D₂ : Y₂ ≅ X₂⟦d₂⟧) (D₁ : Y₁ ≅ X₁⟦d₁⟧) (D₀ : Y₀ ≅ X₀⟦d₀⟧) (p : X₂ ⟶ X₁) (q : X₁ ⟶ X₀) :
    (D₂.hom ≫ p⟦d₂⟧' ≫ (shiftFunctorAdd' C d₁ (d₂ - d₁) d₂ (add_sub_cancel _ _)).hom.app X₁ ≫
        D₁.inv⟦d₂ - d₁⟧') ≫
      (D₁.hom ≫ q⟦d₁⟧' ≫ (shiftFunctorAdd' C d₀ (d₁ - d₀) d₁ (add_sub_cancel _ _)).hom.app X₀ ≫
        D₀.inv⟦d₁ - d₀⟧')⟦d₂ - d₁⟧' =
    D₂.hom ≫ (p ≫ q)⟦d₂⟧' ≫ (shiftFunctorAdd' C d₀ (d₂ - d₀) d₂ (add_sub_cancel _ _)).hom.app X₀ ≫
      D₀.inv⟦d₂ - d₀⟧' ≫
        (shiftFunctorAdd' C (d₁ - d₀) (d₂ - d₁) (d₂ - d₀) (by omega)).hom.app Y₀ := by
  simp only [Category.assoc, Functor.map_comp]
  rw [← Functor.map_comp_assoc (shiftFunctor C (d₂ - d₁)) D₁.inv D₁.hom, Iso.inv_hom_id,
    Functor.map_id, Category.id_comp]
  congr 2
  rw [(shiftFunctorAdd' C (d₁ - d₀) (d₂ - d₁) (d₂ - d₀) (by omega)).hom.naturality D₀.inv,
    ← shiftFunctorAdd'_assoc_hom_app_assoc d₀ (d₁ - d₀) (d₂ - d₁) d₁ (d₂ - d₀) d₂
      (add_sub_cancel _ _) (by omega) (by omega),
    (shiftFunctorAdd' C d₁ (d₂ - d₁) d₂ (add_sub_cancel _ _)).hom.naturality_assoc q,
    Functor.comp_map, Functor.comp_map]

end TauCeti
