/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Karoubi.Basic

/-!
# Retracts of distinguished triangles and uniqueness of pretriangulations

In a pretriangulated category `C`, a retract (in the category of triangles) of a distinguished
triangle is distinguished. Mapped to the idempotent completion `Karoubi C`, whose distinguished
triangles are by definition closed under retracts, the retract becomes distinguished there, and
the embedding `toKaroubi C` reflects distinguished triangles.

A pretriangulation is determined by any smaller one: if every triangle distinguished for a
pretriangulation `P₁` of `C` is distinguished for a pretriangulation `P₂` with the same shift, then
`P₁ = P₂`. Indeed a triangle distinguished for `P₂` is isomorphic to the triangle of `P₁` on its
first morphism, as two distinguished triangles on the same morphism are isomorphic. With the
first result, this shows that the pretriangulation of the idempotent completion is unique
(`TauCeti/CategoryTheory/Triangulated/Karoubi/Triangulated.lean`).

If a class of objects is closed under cones, so is its retract closure: the cone of a morphism
between retracts is a retract of the cone of a morphism between the ambient objects.

## Main results

* `CategoryTheory.Pretriangulated.distinguished_of_retract`: retracts of distinguished triangles
  are distinguished.
* `CategoryTheory.Pretriangulated.ext_of_subset`: a pretriangulation whose distinguished triangles
  are distinguished for a second pretriangulation equals it.
* `CategoryTheory.ObjectProperty.isTriangulatedClosed₃_retractClosure`: the retract closure of a
  class closed under cones is closed under cones.

## References

* P. Balmer and M. Schlichting, *Idempotent completion of triangulated categories*, J. Algebra
  236 (2001), Lemma 1.6 (the summands of a distinguished direct sum of triangles are
  distinguished) and the proof of Theorem 1.5 (1.18).
-/

public section

namespace CategoryTheory.Pretriangulated

open Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]

section

variable [Pretriangulated C]

/-- **Retracts of distinguished triangles** are distinguished: if a triangle `T` is a retract of a
distinguished triangle `T'`, in the category of triangles, then `T` is distinguished. -/
theorem distinguished_of_retract {T T' : Triangle C} (r : Retract T T') (hT' : T' ∈ distTriang C) :
    T ∈ distTriang C := by
  rw [← (Idempotents.toKaroubi C).map_distinguished_iff]
  -- In `Karoubi C`, the image of `T'` is a retract of the image of a distinguished triangle of
  -- `C`, hence so is the image of `T`.
  obtain ⟨D, hD, ⟨r'⟩⟩ := (Idempotents.Karoubi.mem_distTriang_iff _).1
    ((Idempotents.toKaroubi C).map_distinguished T' hT')
  exact (Idempotents.Karoubi.mem_distTriang_iff _).2
    ⟨D, hD, ⟨(r.map (Idempotents.toKaroubi C).mapTriangle).trans r'⟩⟩

end

/-- **A pretriangulation is determined by any smaller one**: if every triangle distinguished for
a pretriangulation `P₁` of `C` is distinguished for a pretriangulation `P₂` (for the same shift),
then `P₁ = P₂`. -/
theorem ext_of_subset {P₁ P₂ : Pretriangulated C}
    (h : P₁.distinguishedTriangles ⊆ P₂.distinguishedTriangles) : P₁ = P₂ := by
  suffices h' : P₂.distinguishedTriangles ⊆ P₁.distinguishedTriangles by
    cases P₁
    cases P₂
    congr
    exact h.antisymm h'
  intro T hT
  obtain ⟨Z, g, k, hT₁⟩ := P₁.distinguished_cocone_triangle T.mor₁
  -- For `P₂`, both `T` and the triangle of `P₁` on `T.mor₁` are distinguished.
  let := P₂
  obtain ⟨e, -⟩ := exists_iso_of_arrow_iso _ _ hT (h hT₁) (Iso.refl _)
  exact P₁.isomorphic_distinguished _ hT₁ _ e

end CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The retract closure of a class closed under cones is closed under cones**: if
`X ⟶ Y ⟶ Z ⟶ X⟦1⟧` is distinguished and `X` and `Y` are retracts of objects of `P`, then so is
`Z`. -/
instance isTriangulatedClosed₃_retractClosure (P : ObjectProperty C) [P.IsTriangulatedClosed₃] :
    P.retractClosure.IsTriangulatedClosed₃ := by
  refine .mk' fun T hT ⟨X', hX', ⟨r₁⟩⟩ ⟨Y', hY', ⟨r₂⟩⟩ ↦ ?_
  obtain ⟨Z', g, h, hT'⟩ := distinguished_cocone_triangle (r₁.r ≫ T.mor₁ ≫ r₂.i)
  -- The cone `Z` maps to the cone `Z'` of `X' ⟶ X ⟶ Y ⟶ Y'` and back.
  obtain ⟨α, hα₁, hα₂⟩ :=
    complete_distinguished_triangle_morphism T _ hT hT' r₁.i r₂.i (by simp)
  obtain ⟨β, hβ₁, hβ₂⟩ :=
    complete_distinguished_triangle_morphism _ T hT' hT r₁.r r₂.r (by simp)
  dsimp at hα₁ hα₂ hβ₁ hβ₂
  have : IsIso (α ≫ β) := isIso₃_of_isIso₁₂
    (Triangle.homMk T T (𝟙 _) (𝟙 _) (α ≫ β) (by simp) (by simp [reassoc_of% hα₁, hβ₁])
      (by simp [← hβ₂, ← reassoc_of% hα₂, ← Functor.map_comp])) hT hT (IsIso.id _) (IsIso.id _)
  let s : Retract T.obj₃ Z' := ⟨α, β ≫ inv (α ≫ β), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  obtain ⟨Z'', hZ'', ⟨e⟩⟩ := P.ext_of_isTriangulatedClosed₃' _ hT' hX' hY'
  exact ⟨Z'', hZ'', ⟨s.trans (Retract.ofIso e)⟩⟩

end CategoryTheory.ObjectProperty
