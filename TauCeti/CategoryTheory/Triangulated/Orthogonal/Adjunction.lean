/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.CategoryTheory.Adjunction.IsoUnit
import TauCeti.CategoryTheory.Localization.Bousfield
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Cones of morphisms inverted by a right adjoint

Let `L ⊣ R` be an adjunction, where the target of `R` has zero morphisms and the essential image of
`L` is stable under the shift by `-1`. If `R` inverts the first morphism of a distinguished
triangle, it kills the third object (`CategoryTheory.Adjunction.isZero_obj_obj₃_of_isIso_map`). The
target of `R` needs no shift or triangulated structure. The kernel of `R` is the right orthogonal of
the essential image of `L` (`CategoryTheory.Adjunction.rightOrthogonal_essImage_iff`).

When the first map is a counit at `A`, it suffices that the unit at `R A` is an epimorphism
(`CategoryTheory.Adjunction.isZero_obj_of_distTriang_counit`).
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
  exact L.essImage.rightOrthogonal_obj₃_of_isColocal hT ((adj.isColocal_essImage_iff _).2 h)

/-- If the unit at `R A` is an epimorphism, `R` kills the third object of any distinguished
triangle starting with the counit at `A`, provided the essential image of `L` is stable under
the shift by `-1`. In particular, the hypothesis on the unit holds when `L` is full. -/
theorem isZero_obj_of_distTriang_counit {A B : D} [Epi (adj.unit.app (R.obj A))]
    {g : A ⟶ B} {h : B ⟶ (L.obj (R.obj A))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj.counit.app A) g h ∈ distTriang D) : IsZero (R.obj B) :=
  adj.isZero_obj_obj₃_of_isIso_map hT (adj.isIso_map_counit_app_of_epi_unit_app A)

end CategoryTheory.Adjunction
