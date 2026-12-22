/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Commutation with the shift by zero

A functor `F` that commutes with shifts has an isomorphism `F (X⟦0⟧) ≅ (F X)⟦0⟧`, which by the
axioms of `CategoryTheory.Functor.CommShift` is determined by the isomorphisms `X⟦0⟧ ≅ X` and
`(F X)⟦0⟧ ≅ F X`. This file records consequences of this fact in the form in which they occur when
a morphism given by a formula in all shifts is specialised to the shift by `0`.

## Main declarations

* `CategoryTheory.Functor.commShiftIso_zero_inv_app_comp_map_shiftFunctorZero_hom_app`: the
  composite `(F X)⟦0⟧ ≅ F (X⟦0⟧) ≅ F X` is the canonical isomorphism.
* `CategoryTheory.Functor.comp_map_shiftFunctorZero_inv_app_comp_commShiftIso_zero_hom_app`: the
  isomorphism `F (X⟦0⟧) ≅ (F X)⟦0⟧` allows one to move the shift by `0` across a morphism with
  target `F X`.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A] (F : C ⥤ D) [F.CommShift A]

/-- The inverse of `F (X⟦0⟧) ≅ (F X)⟦0⟧`, followed by `F (X⟦0⟧) ≅ F X`, is `(F X)⟦0⟧ ≅ F X`. -/
@[reassoc]
lemma commShiftIso_zero_inv_app_comp_map_shiftFunctorZero_hom_app (X : C) :
    (F.commShiftIso (0 : A)).inv.app X ≫ F.map ((shiftFunctorZero C A).hom.app X) =
      (shiftFunctorZero D A).hom.app (F.obj X) := by
  simp [F.commShiftIso_zero A, ← Functor.map_comp]

/-- For a morphism `ε : Z ⟶ F X`, applying `X ≅ X⟦0⟧` and then `F (X⟦0⟧) ≅ (F X)⟦0⟧` after `ε` is
the same as applying `Z ≅ Z⟦0⟧` and then `ε⟦0⟧`. -/
@[reassoc]
lemma comp_map_shiftFunctorZero_inv_app_comp_commShiftIso_zero_hom_app {Z : D} {X : C}
    (ε : Z ⟶ F.obj X) :
    ε ≫ F.map ((shiftFunctorZero C A).inv.app X) ≫ (F.commShiftIso (0 : A)).hom.app X =
      (shiftFunctorZero D A).inv.app Z ≫ ε⟦(0 : A)⟧' := by
  have h : ε ≫ (shiftFunctorZero D A).inv.app (F.obj X) =
      (shiftFunctorZero D A).inv.app Z ≫ ε⟦(0 : A)⟧' :=
    (shiftFunctorZero D A).inv.naturality ε
  rw [← h]
  simp [F.commShiftIso_zero A, ← Functor.map_comp_assoc]

end CategoryTheory.Functor
