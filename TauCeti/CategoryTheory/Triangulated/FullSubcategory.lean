/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty.Stably
import TauCeti.CategoryTheory.Triangulated.Biproduct

/-!
# Distinguished triangles of triangulated subcategories

Let `P` be a triangulated subcategory of a pretriangulated category `C`. A distinguished triangle
of `C` whose first two vertices lie in `P` is, up to isomorphism, the image of a distinguished
triangle of the full subcategory `P.FullSubcategory`: complete the first morphism to a
distinguished triangle of the subcategory, and compare its image with the given triangle along the
identities of the first two vertices. In particular its third vertex is isomorphic to an object of
the subcategory, even though the given connecting morphism only exists in `C`.

The cone of a retract of a morphism is a retract of its cone: the morphisms of triangles extending
the retraction compose to an endomorphism that is the identity on two vertices, hence invertible.
Consequently, if a class of objects is closed under cones, so is its retract closure: a morphism
between retracts is a retract of a morphism between the ambient objects.

## Main results

* `CategoryTheory.Pretriangulated.nonempty_retract_obj₃_of_retractArrow`: if the first morphism of
  a distinguished triangle is a retract of the first morphism of another, then the third object of
  the first triangle is a retract of the third object of the other.
* `CategoryTheory.ObjectProperty.exists_distTriang_mapTriangle_iso`: an ambient distinguished
  triangle with its first two vertices in `P` is isomorphic to the image of a distinguished
  triangle of `P.FullSubcategory`.
* `CategoryTheory.ObjectProperty.isClosedUnderCancellation_of_isTriangulatedClosed₁` and
  `CategoryTheory.ObjectProperty.isClosedUnderCancellation_of_isTriangulatedClosed₃`: if a
  biproduct `X ⊞ Y` and one of its summands lie in a strictly full triangulated subcategory, so does
  the other summand.
* `CategoryTheory.ObjectProperty.prop_biprod_obj₂_of_distTriang`: for two distinguished triangles
  whose biproducts of first and third vertices lie in a strictly full extension-closed subcategory,
  the biproduct of their middle vertices also lies in the subcategory.
* `CategoryTheory.ObjectProperty.isTriangulatedClosed₃_retractClosure`: the retract closure of a
  class closed under cones is closed under cones.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Cones of retracts of morphisms.** In distinguished triangles `T` and `T'`, if the first
morphism of `T` is a retract of the first morphism of `T'` in the arrow category, then the third
object of `T` is a retract of the third object of `T'`. -/
theorem nonempty_retract_obj₃_of_retractArrow {T T' : Triangle C} (hT : T ∈ distTriang C)
    (hT' : T' ∈ distTriang C) (h : RetractArrow T.mor₁ T'.mor₁) :
    Nonempty (Retract T.obj₃ T'.obj₃) := by
  obtain ⟨a, ha₂, ha₃⟩ :=
    complete_distinguished_triangle_morphism T T' hT hT' h.i.left h.i.right h.i_w.symm
  obtain ⟨b, hb₂, hb₃⟩ :=
    complete_distinguished_triangle_morphism T' T hT' hT h.r.left h.r.right h.r_w.symm
  let φ : T ⟶ T := Triangle.homMk _ _ (𝟙 _) (𝟙 _) (a ≫ b) (by simp)
    (by rw [reassoc_of% ha₂, hb₂, ← Category.assoc, h.retract_right, Category.id_comp])
    (by rw [Category.assoc, ← hb₃, ← reassoc_of% ha₃, ← Functor.map_comp, h.retract_left])
  have : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ hT hT (inferInstanceAs (IsIso (𝟙 _)))
    (inferInstanceAs (IsIso (𝟙 _)))
  refine ⟨{ i := a, r := b ≫ inv φ.hom₃, retract := ?_ }⟩
  rw [← Category.assoc]
  exact IsIso.hom_inv_id φ.hom₃

end CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)

/-- **Ambient triangles in a triangulated subcategory**: a distinguished triangle of `C` whose
first two vertices lie in `P` is isomorphic to the image of a distinguished triangle of
`P.FullSubcategory` under the inclusion. -/
theorem exists_distTriang_mapTriangle_iso [P.IsTriangulated] {T : Triangle C}
    (hT : T ∈ distTriang C) (h₁ : P T.obj₁) (h₂ : P T.obj₂) :
    ∃ T' ∈ distTriang P.FullSubcategory, Nonempty (P.ι.mapTriangle.obj T' ≅ T) := by
  obtain ⟨Z, g, h, hT'⟩ := distinguished_cocone_triangle
    (P.fullyFaithfulι.preimage T.mor₁ : (⟨T.obj₁, h₁⟩ : P.FullSubcategory) ⟶ ⟨T.obj₂, h₂⟩)
  exact ⟨_, hT', ⟨isoTriangleOfIso₁₂ _ _ (P.ι.map_distinguished _ hT') hT (Iso.refl _)
    (Iso.refl _) (by simp)⟩⟩

-- see Note [lower instance priority]
/-- **Cancellation of summands**: a strictly full subcategory closed under taking first vertices of
distinguished triangles contains `X` if it contains `X ⊞ Y` and `Y`. -/
instance (priority := 100) isClosedUnderCancellation_of_isTriangulatedClosed₁
    [P.IsTriangulatedClosed₁] [P.IsClosedUnderIsomorphisms] : P.IsClosedUnderCancellation where
  prop_of_biprod {X Y} hXY hY :=
    P.ext_of_isTriangulatedClosed₁ _ (binaryBiproductTriangle_distinguished X Y) hXY hY

-- see Note [lower instance priority]
/-- **Cancellation of summands**: a strictly full subcategory closed under taking cones of
distinguished triangles contains `X` if it contains `X ⊞ Y` and `Y`. -/
instance (priority := 100) isClosedUnderCancellation_of_isTriangulatedClosed₃
    [P.IsTriangulatedClosed₃] [P.IsClosedUnderIsomorphisms] : P.IsClosedUnderCancellation where
  prop_of_biprod {X Y} hXY hY :=
    P.ext_of_isTriangulatedClosed₃ _ (binaryBiproductTriangle_distinguished Y X) hY
      (P.prop_of_iso (biprod.braiding X Y) hXY)

/-- **Biproduct of two distinguished triangles**: if `T₁` and `T₂` are distinguished triangles such
that `T₁.obj₁ ⊞ T₂.obj₁` and `T₁.obj₃ ⊞ T₂.obj₃` lie in a strictly full subcategory closed under
extensions, then `T₁.obj₂ ⊞ T₂.obj₂` also lies in it. -/
theorem prop_biprod_obj₂_of_distTriang [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms]
    {T₁ T₂ : Triangle C} (hT₁ : T₁ ∈ distTriang C) (hT₂ : T₂ ∈ distTriang C)
    (h₁ : P (T₁.obj₁ ⊞ T₂.obj₁)) (h₃ : P (T₁.obj₃ ⊞ T₂.obj₃)) :
    P (T₁.obj₂ ⊞ T₂.obj₂) :=
  P.ext_of_isTriangulatedClosed₂ _ (Triangle.biprod_distinguished hT₁ hT₂) h₁ h₃

/-- **The retract closure of a class closed under cones is closed under cones**: if
`X ⟶ Y ⟶ Z ⟶ X⟦1⟧` is distinguished and `X` and `Y` are retracts of objects of `P`, then so is
`Z`. -/
instance isTriangulatedClosed₃_retractClosure [P.IsTriangulatedClosed₃] :
    P.retractClosure.IsTriangulatedClosed₃ := by
  refine .mk' fun T hT ⟨X', hX', ⟨r₁⟩⟩ ⟨Y', hY', ⟨r₂⟩⟩ ↦ ?_
  obtain ⟨Z', g, h, hT'⟩ := distinguished_cocone_triangle (r₁.r ≫ T.mor₁ ≫ r₂.i)
  -- `T.mor₁` is a retract of `X' ⟶ X ⟶ Y ⟶ Y'`, so the cone `Z` is a retract of its cone `Z'`.
  obtain ⟨s⟩ := nonempty_retract_obj₃_of_retractArrow hT hT'
    { i := Arrow.homMk r₁.i r₂.i (by simp)
      r := Arrow.homMk r₁.r r₂.r (by simp)
      retract := by ext <;> simp }
  obtain ⟨Z'', hZ'', ⟨e⟩⟩ := P.ext_of_isTriangulatedClosed₃' _ hT' hX' hY'
  exact ⟨Z'', hZ'', ⟨s.trans (Retract.ofIso e)⟩⟩

end CategoryTheory.ObjectProperty
