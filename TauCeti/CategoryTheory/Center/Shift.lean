/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Shift.CommShift
public import TauCeti.CategoryTheory.Center.Linear

/-!
# Central elements commuting with the shifts

Let `C` be a category with a shift by an additive monoid `A`. If an element `z` of the centre
`CatCenter C` commutes with the shifts, its components on shifted objects are the shifted
components: `z.app (X⟦a⟧) = (z.app X)⟦a⟧'`, and likewise for the powers of `z`.

## Main results

* `CategoryTheory.CatCenter.app_shift`: the component of `z` on a shifted object is the shift of
  its component.
* `CategoryTheory.CatCenter.pow_app_shift`: the powers of a central element commuting with the
  shifts commute with the shifts.
-/

public section

namespace CategoryTheory.CatCenter

variable {C : Type*} [Category* C] {A : Type*} [AddMonoid A] [HasShift C A]

/-- A central element commuting with the shifts has the shifted component on a shifted object. -/
lemma app_shift (z : CatCenter C) [NatTrans.CommShift z.asHom A] (X : C) (a : A) :
    z.app (X⟦a⟧) = (z.app X)⟦a⟧' := by
  simpa using (NatTrans.shift_app_comm z.asHom a X).symm

/-- A central element commuting with the shifts has powers commuting with the shifts. -/
lemma pow_app_shift (z : CatCenter C) [NatTrans.CommShift z.asHom A] (X : C) (a : A) (n : ℕ) :
    (z ^ n).app (X⟦a⟧) = ((z ^ n).app X)⟦a⟧' := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_app, mul_app, ih, app_shift, Functor.map_comp]

/-- The identity central element commutes with every shift. -/
instance : NatTrans.CommShift (1 : CatCenter C).asHom A :=
  inferInstanceAs (NatTrans.CommShift (𝟙 (𝟭 C)) A)

/-- Natural multiples of a central element commuting with additive shifts commute with them. -/
instance [Preadditive C] [∀ a : A, (shiftFunctor C a).Additive] (n : ℕ) (z : CatCenter C)
    [NatTrans.CommShift z.asHom A] : NatTrans.CommShift (n • z).asHom A where
  shift_comm a := by
    ext X
    simpa [CatCenter.app] using (show (shiftFunctor C a).map ((n • z).app X) = (n • z).app (X⟦a⟧) by
      rw [app_smul, Functor.map_nsmul, app_smul, app_shift])

end CategoryTheory.CatCenter
