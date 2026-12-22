/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.ObjectProperty.Shift

/-!
# Shifts of objects and functors that commute with shifts

The essential image of a functor commuting with shifts is stable under shifts
(`CategoryTheory.Functor.essImage_isStableUnderShift`). No fullness is needed, unlike for the
triangulated subcategory structure on the essential image of a full triangle functor. The image of
the shift closure of a property of objects is the shift closure of the image
(`CategoryTheory.ObjectProperty.map_shiftClosure`).

## Main results

* `CategoryTheory.Functor.essImage_isStableUnderShift`: the essential image of a functor
  commuting with shifts is stable under shifts.
* `CategoryTheory.ObjectProperty.map_shiftClosure`: images commute with shift closures.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A]

/-- The essential image of a functor commuting with shifts is stable under shifts: if
`F.obj X ≅ Y`, then `F.obj (X⟦a⟧) ≅ (F.obj X)⟦a⟧ ≅ Y⟦a⟧`. -/
instance essImage_isStableUnderShift (F : C ⥤ D) [F.CommShift A] :
    F.essImage.IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨by
    rintro Y ⟨X, ⟨e⟩⟩
    exact ⟨X⟦a⟧, ⟨(F.commShiftIso a).app X ≪≫ (shiftFunctor D a).mapIso e⟩⟩⟩

end CategoryTheory.Functor

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A] (P : ObjectProperty C) (F : C ⥤ D) [F.CommShift A]

/-- The image of the shift closure is the shift closure of the image, for a functor that commutes
with the shifts. -/
theorem map_shiftClosure : (P.shiftClosure A).map F = (P.map F).shiftClosure A := by
  apply le_antisymm
  · rw [map_le_iff, shiftClosure_le_iff, ← map_le_iff]
    exact (P.map F).le_shiftClosure
  · rintro Y ⟨Z, a, i, hZ⟩
    obtain ⟨X, hX, ⟨e⟩⟩ := (P.prop_map_iff F Z).mp hZ
    exact (prop_map_iff _ _ _).mpr ⟨X⟦a⟧, ⟨X, a, Iso.refl _, hX⟩,
      ⟨(F.commShiftIso a).app X ≪≫ (shiftFunctor D a).mapIso e ≪≫ i.symm⟩⟩

end CategoryTheory.ObjectProperty
