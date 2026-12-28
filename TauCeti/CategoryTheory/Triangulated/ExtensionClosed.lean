/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Extension-closed properties of objects: finite products and intersections

Let `P` be a property of objects of a pretriangulated category `C` which is closed under
extensions: whenever `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` is distinguished and `P X₁`, `P X₃` hold, so does
`P X₂` (`ObjectProperty.IsTriangulatedClosed₂`). Since `X ⨯ Y` is the middle vertex of the split
distinguished triangle `X ⟶ X ⨯ Y ⟶ Y ⟶ X⟦1⟧`, such a property is closed under binary products,
and under finite products once it also contains a zero object.

Mathlib records these facts for triangulated subcategories (`ObjectProperty.IsTriangulated`);
here no stability under shifts is assumed. This applies, for instance, to the aisles and coaisles
of a `t`-structure and to its heart. The proofs are Mathlib's instances for
`ObjectProperty.IsTriangulated` in `Mathlib.CategoryTheory.Triangulated.Subcategory`, with the
hypothesis weakened to `IsTriangulatedClosed₂`.

Intersections of triangulated subcategories are triangulated subcategories. So a class of objects
generates a smallest triangulated subcategory with any further property that is stable under
intersections.

## Main results

* `CategoryTheory.ObjectProperty.isClosedUnderBinaryProducts_of_isTriangulatedClosed₂`
* `CategoryTheory.ObjectProperty.isClosedUnderFiniteProducts_of_isTriangulatedClosed₂`
* `CategoryTheory.ObjectProperty.isTriangulated_iInf`: the intersection of a family of strictly full
  triangulated subcategories is a triangulated subcategory.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)

/-- Extensions of objects of a nonempty class of zero objects by objects of `P` give
exactly the isomorphism closure of `P`. -/
theorem extensionProduct_of_le_isZero {Q : ObjectProperty C} [Q.Nonempty] (h : Q ≤ IsZero) :
    P.extensionProduct Q = P.isoClosure := by
  refine le_antisymm ?_ ?_
  · intro X hX
    obtain ⟨S, L, a, b, c, hT, hS, hL⟩ := (P.extensionProduct_iff Q X).1 hX
    have : IsIso a := (Triangle.isZero₃_iff_isIso₁ _ hT).mp (h L hL)
    exact prop_isoClosure hS a
  · obtain ⟨Z, hZ⟩ := Q.exists_prop_of_nonempty
    have : Q.ContainsZero := ⟨Z, h Z hZ, hZ⟩
    rw [isoClosure_le_iff]
    exact le_extensionProduct_left Q

/-- A property of objects closed under extensions and isomorphisms is closed under binary
products. -/
instance (priority := 100) isClosedUnderBinaryProducts_of_isTriangulatedClosed₂
    [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine P.prop_of_iso ?_ (P.ext_of_isTriangulatedClosed₂ _
      (binaryProductTriangle_distinguished _ _)
      (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).invFun p.isLimit)

/-- A property of objects closed under extensions and isomorphisms which contains a zero object
is closed under finite products. -/
instance (priority := 100) isClosedUnderFiniteProducts_of_isTriangulatedClosed₂
    [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms] [P.ContainsZero] :
    P.IsClosedUnderFiniteProducts :=
  .mk'

/-- The intersection of a family of triangulated subcategories that are closed under isomorphisms is
a triangulated subcategory. -/
instance isTriangulated_iInf {ι : Sort*} (Q : ι → ObjectProperty C) [∀ i, (Q i).IsTriangulated]
    [∀ i, (Q i).IsClosedUnderIsomorphisms] : (⨅ i, Q i).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, by
    simp only [iInf_apply, iInf_Prop_eq]
    exact fun i ↦ (Q i).prop_zero⟩
  isStableUnderShiftBy a := ⟨fun X hX ↦ by
    rw [prop_shift_iff]
    simp only [iInf_apply, iInf_Prop_eq] at hX ⊢
    exact fun i ↦ (Q i).le_shift a X (hX i)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    simp only [iInf_apply, iInf_Prop_eq] at h₁ h₃ ⊢
    exact fun i ↦ (Q i).ext_of_isTriangulatedClosed₂ T hT (h₁ i) (h₃ i)

end CategoryTheory.ObjectProperty
