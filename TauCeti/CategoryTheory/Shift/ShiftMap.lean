/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftSequence

/-!
# Morphisms of degree zero under a functor with a shift sequence

For a functor `F : C ⥤ A` with a shift sequence, a morphism `f : X ⟶ Y⟦n⟧` induces morphisms
`F.shiftMap f a a' : (F.shift a).obj X ⟶ (F.shift a').obj Y` for `n + a = a'`. When `n = 0`, only
propositionally, this file identifies `F.shiftMap f a a` with the image under `F.shift a` of the
morphism `X ⟶ Y` obtained from `f` by the identification of the shift by `n` with the identity.

## Main results

* `CategoryTheory.Functor.shiftMap_eq_map_comp_shiftFunctorZero'`
-/

public section

namespace CategoryTheory.Functor

/-- For a morphism `f : X ⟶ Y⟦n⟧` with `n = 0`, the morphism `F.shiftMap f a a` is the image under
`F.shift a` of `f` followed by the identification `Y⟦n⟧ ≅ Y`. -/
theorem shiftMap_eq_map_comp_shiftFunctorZero' {C A G : Type*}
    [Category* C] [Category* A] [AddMonoid G] [HasShift C G] (F : C ⥤ A) [F.ShiftSequence G]
    {X Y : C} {n : G} (f : X ⟶ Y⟦n⟧) (hn : n = 0) (a : G) :
    F.shiftMap f a a (by rw [hn, zero_add]) =
      (F.shift a).map (f ≫ (shiftFunctorZero' C n hn).hom.app Y) := by
  subst hn
  simp [Functor.shiftMap, shiftFunctorZero']

end CategoryTheory.Functor
