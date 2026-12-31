/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Comparing factorizations after a shift

For a functor commuting with shifts, two composites can be compared via factorizations of
their shifts through different objects. Only the shift in the target needs to be faithful.
-/

public section

namespace CategoryTheory.Functor

/-- Suppose `Q` commutes with shifts and the shift by `b = b' + k` in the target is faithful.
Factor the shifts of `φ` and `d` through `z` and the shift of `w`, and through `h` and the shift
of `v`, respectively. The square commutes after applying `Q` if `ε` compares `w` with `v` via
the shift of `sB` and its shift by `k` compares `z` with `h` via the shift of `sA`. -/
lemma map_comp_eq_of_shift_comp {C D : Type*} [Category* C] [Category* D]
    {M : Type*} [AddMonoid M] [HasShift C M] [HasShift D M] (Q : C ⥤ D) [Q.CommShift M]
    {b' k b : M} (hb : b' + k = b) [(shiftFunctor D b).Faithful]
    {A B X Y F Z : C} {φ : A ⟶ B} {d : X ⟶ Y} {sA : A ⟶ X} {sB : B ⟶ Y}
    {z : A⟦b⟧ ⟶ F⟦k⟧} {w : F ⟶ B⟦b'⟧} {h : X⟦b⟧ ⟶ Z⟦k⟧} {v : Z ⟶ Y⟦b'⟧}
    (ε : Q.obj F ⟶ Q.obj Z)
    (hφ : φ⟦b⟧' ≫ (CategoryTheory.shiftFunctorAdd' _ b' k b hb).hom.app B = z ≫ w⟦k⟧')
    (hd : h ≫ v⟦k⟧' = d⟦b⟧' ≫ (CategoryTheory.shiftFunctorAdd' _ b' k b hb).hom.app Y)
    (hw : Q.map (w ≫ sB⟦b'⟧') = ε ≫ Q.map v)
    (hz : Q.map z ≫ (Q.commShiftIso k).hom.app F ≫ ε⟦k⟧' =
      Q.map (sA⟦b⟧' ≫ h) ≫ (Q.commShiftIso k).hom.app Z) :
    Q.map (φ ≫ sB) = Q.map (sA ≫ d) := by
  let β := CategoryTheory.shiftFunctorAdd' C b' k b hb
  have h₁ : (φ ≫ sB)⟦b⟧' ≫ β.hom.app Y = z ≫ (w ≫ sB⟦b'⟧')⟦k⟧' := by
    rw [Functor.map_comp, Category.assoc, β.hom.naturality, reassoc_of% hφ, Functor.map_comp]
    simp only [Functor.comp_map]
  have h₂ : (sA ≫ d)⟦b⟧' ≫ β.hom.app Y = (sA⟦b⟧' ≫ h) ≫ v⟦k⟧' := by
    rw [Functor.map_comp, Category.assoc, Category.assoc, hd]
  have h₃ : Q.map ((φ ≫ sB)⟦b⟧') = Q.map ((sA ≫ d)⟦b⟧') := by
    -- Compare maps into the iterated shift, then move the last shift past `Q`.
    rw [← cancel_mono (Q.map (β.hom.app Y))]
    simp only [← Functor.map_comp, h₁, h₂]
    rw [← cancel_mono ((Q.commShiftIso k).hom.app _), Q.map_comp z, Q.map_comp (_ ≫ h)]
    simp only [Category.assoc, Functor.commShiftIso_hom_naturality, hw]
    rw [Functor.map_comp, ← reassoc_of% hz]
  apply (CategoryTheory.shiftFunctor D b).map_injective
  rw [← cancel_epi ((Q.commShiftIso b).hom.app _), ← Functor.commShiftIso_hom_naturality,
    ← Functor.commShiftIso_hom_naturality, h₃]

end CategoryTheory.Functor
