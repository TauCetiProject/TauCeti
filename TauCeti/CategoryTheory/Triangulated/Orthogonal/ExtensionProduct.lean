/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure
import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
import TauCeti.CategoryTheory.Triangulated.CoproductTriangle
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjoint

/-!
# Extension products of orthogonal subcategories

Let `P` and `Q` be triangulated subcategories of a triangulated category such that every morphism
from an object of `P` to an object of `Q` vanishes. The objects `X` with a distinguished triangle
`Y ⟶ X ⟶ Z ⟶ Y⟦1⟧`, where `Y` is in `P` and `Z` is in `Q`, form Mathlib's
`CategoryTheory.ObjectProperty.extensionProduct P Q`. This class is again a triangulated
subcategory.

Suppose moreover that the category has coproducts and that `P` and `Q` are closed under them. Then
such triangles exist for all objects as soon as they exist for a class of objects that generates the
category under triangles and coproducts. For `P = Q.leftOrthogonal`, where `Q` is a triangulated
subcategory closed under coproducts, this gives a left adjoint of the inclusion of `Q`, without a
presentability or compactness assumption.

## Main results

* `CategoryTheory.ObjectProperty.extensionProduct_le_extensionProduct_swap`: if `Q` is stable under
  the shift by `1` and right orthogonal to `P`, an extension of an object of `P` by an object of
  `Q` splits, so it is also an extension in the other order.
* `CategoryTheory.ObjectProperty.rightOrthogonal_extensionProduct`: the right orthogonal of an
  extension product is the intersection of the right orthogonals.
* `CategoryTheory.ObjectProperty.isTriangulated_extensionProduct`: the extension product of
  triangulated subcategories `P` and `Q`, with `Q` right orthogonal to `P`, is triangulated.
* `CategoryTheory.ObjectProperty.isRightAdjoint_ι_of_localizingClosure_eq_top`: if the localizing
  closure of `S` is everything, `Q` is a triangulated subcategory closed under coproducts, and each
  object of `S` has a triangle as above for `P = Q.leftOrthogonal`, then the inclusion of `Q` has a
  left adjoint.

## References

* A. A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  Section 1.3.9 and Lemme 1.3.10, for the extension product and its associativity.
* H. Krause, *Localization theory for triangulated categories*, in *Triangulated categories*, LMS
  Lecture Note Series 375 (2010), Section 4.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P Q : ObjectProperty C}

/-- If `Q` is stable under the shift by `1` and right orthogonal to `P`, then every object `X` with
a distinguished triangle `Z ⟶ X ⟶ Y ⟶ Z⟦1⟧`, where `Z` is in `Q` and `Y` is in `P`, also has a
distinguished triangle `Y' ⟶ X ⟶ Z' ⟶ Y'⟦1⟧` with `Y'` in `P` and `Z'` in `Q`. -/
theorem extensionProduct_le_extensionProduct_swap [Q.IsStableUnderShiftBy (1 : ℤ)]
    (h : Q ≤ P.rightOrthogonal) : Q.extensionProduct P ≤ P.extensionProduct Q := by
  intro X ⟨Z, Y, f, g, δ, hT, hZ, hY⟩
  -- The connecting morphism vanishes, so `X` is the biproduct of `Z` and `Y`.
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT
    (h _ (Q.le_shift (1 : ℤ) Z hZ) δ hY)
  exact prop_of_iso _ (e ≪≫ biprod.braiding Z Y).symm
    ⟨_, _, _, _, _, binaryBiproductTriangle_distinguished Y Z, hY, hZ⟩

/-- If `P` and `Q` contain zero objects, then an object is right orthogonal to their extension
product exactly when it is right orthogonal to both of them. -/
theorem rightOrthogonal_extensionProduct [P.ContainsZero] [Q.ContainsZero] :
    (P.extensionProduct Q).rightOrthogonal = P.rightOrthogonal ⊓ Q.rightOrthogonal :=
  le_antisymm
    (le_inf (antitone_rightOrthogonal (le_extensionProduct_left _))
      (antitone_rightOrthogonal (le_extensionProduct_right _)))
    ((le_leftOrthogonal_iff_le_rightOrthogonal _ _).1 (extensionProduct_le_of_isTriangulatedClosed₂
      ((le_leftOrthogonal_iff_le_rightOrthogonal _ _).2 inf_le_left)
      ((le_leftOrthogonal_iff_le_rightOrthogonal _ _).2 inf_le_right)))

/-- If `P` and `Q` are triangulated subcategories and `Q` is right orthogonal to `P`, then their
extension product is a triangulated subcategory. -/
theorem isTriangulated_extensionProduct [IsTriangulated C] [P.IsTriangulated] [Q.IsTriangulated]
    (h : Q ≤ P.rightOrthogonal) : (P.extensionProduct Q).IsTriangulated where
  exists_zero := by
    obtain ⟨Z, hZ, hP⟩ := P.exists_prop_of_containsZero
    exact ⟨Z, hZ, le_extensionProduct_left (Q := Q) _ hP⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    have hPQ : (P.extensionProduct Q).extensionProduct (P.extensionProduct Q) T.obj₂ :=
      ⟨_, _, _, _, _, hT, h₁, h₃⟩
    -- `(P * Q) * (P * Q) = P * (Q * P) * Q ≤ P * (P * Q) * Q = (P * P) * (Q * Q)`
    rw [extensionProduct_assoc, ← extensionProduct_assoc Q] at hPQ
    have hPPQQ := monotone_extensionProduct_right P (monotone_extensionProduct_left Q
      (extensionProduct_le_extensionProduct_swap h)) _ hPQ
    rw [extensionProduct_assoc P Q, ← extensionProduct_assoc P P] at hPPQQ
    have h' := monotone_extensionProduct_left _
      (extensionProduct_le_of_isTriangulatedClosed₂' le_rfl le_rfl) _
      (monotone_extensionProduct_right _
        (extensionProduct_le_of_isTriangulatedClosed₂' le_rfl le_rfl) _ hPPQQ)
    rwa [extensionProduct_isoClosure_left, extensionProduct_isoClosure_right] at h'

/-- Let `Q` be a triangulated subcategory closed under coproducts, and let `S` be a class of
objects whose localizing closure contains every object. If each object `X` of `S` has a
distinguished triangle `Y ⟶ X ⟶ Z ⟶ Y⟦1⟧` with `Y` left orthogonal to `Q` and `Z` in `Q`, then the
inclusion of `Q` has a left adjoint. -/
theorem isRightAdjoint_ι_of_localizingClosure_eq_top [IsTriangulated C] [HasCoproducts.{v} C]
    [Q.IsTriangulated] [∀ J : Type v, Q.IsClosedUnderColimitsOfShape (Discrete J)]
    {S : ObjectProperty C} (hS : S.localizingClosure = ⊤)
    (h : S ≤ Q.leftOrthogonal.extensionProduct Q) : Q.ι.IsRightAdjoint := by
  have := isTriangulated_extensionProduct Q.le_rightOrthogonal_leftOrthogonal
  exact Q.isRightAdjoint_ι_iff_extensionProduct_eq_top.2 (top_unique (hS ▸ localizingClosure_le h))

end CategoryTheory.ObjectProperty
