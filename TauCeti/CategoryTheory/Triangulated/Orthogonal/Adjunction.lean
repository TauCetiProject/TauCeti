/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Cones of morphisms inverted by a right adjoint

Let `L ⊣ R` be an adjunction, where the target of `R` has zero morphisms and the essential image of
`L` is stable under the shift by `-1`. If `R` inverts the first morphism of a distinguished
triangle, it kills the third object (`CategoryTheory.Adjunction.isZero_obj_obj₃_of_isIso_map`). The
target of `R` needs no shift or triangulated structure. The kernel of `R` is the right orthogonal of
the essential image of `L` (`CategoryTheory.Adjunction.rightOrthogonal_essImage_iff`).
-/

public section

open CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [L.essImage.IsStableUnderShiftBy (-1 : ℤ)]

include adj in
/-- Let `L ⊣ R`, where the target of `R` has zero morphisms and the essential image of `L` is stable
under the shift by `-1`. If `R` inverts the first morphism of a distinguished triangle, it kills the
third object. -/
theorem isZero_obj_obj₃_of_isIso_map {T : Triangle D} (hT : T ∈ distTriang D)
    (h : IsIso (R.map T.mor₁)) : IsZero (R.obj T.obj₃) := by
  apply (adj.rightOrthogonal_essImage_iff _).1
  apply L.essImage.rightOrthogonal_obj₃_of_isColocal hT
  -- On objects of the image, postcomposition corresponds under adjunction to
  -- postcomposition with the isomorphism `R.map T.mor₁`.
  rw [← L.isoClosure_eq_essImage, ObjectProperty.isoClosure_isColocal]
  rintro _ ⟨X, rfl⟩
  exact (adj.comp_map_bijective_iff T.mor₁ X).1
    (ObjectProperty.isColocal_of_isIso ⊤ (R.map T.mor₁) X trivial)

end CategoryTheory.Adjunction
