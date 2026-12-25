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
the embedding `toKaroubi C` reflects distinguished triangles. Likewise, the cone of a retract of a
morphism is a retract of its cone: the morphisms of triangles extending the retraction compose to
an endomorphism that is the identity on two vertices, hence invertible.

A pretriangulation is determined by any smaller one: if every triangle distinguished for a
pretriangulation `P₁` of `C` is distinguished for a pretriangulation `P₂` with the same shift, then
`P₁ = P₂`. Indeed a triangle distinguished for `P₂` is isomorphic to the triangle of `P₁` on its
first morphism, as two distinguished triangles on the same morphism are isomorphic. With the
first result, this shows that the pretriangulation of the idempotent completion is unique
(`TauCeti/CategoryTheory/Triangulated/Karoubi/Triangulated.lean`).

## Main results

* `CategoryTheory.Pretriangulated.distinguished_of_retract`: retracts of distinguished triangles
  are distinguished.
* `CategoryTheory.Pretriangulated.nonempty_retract_obj₃_of_retractArrow`: if the first morphism of
  a distinguished triangle is a retract of the first morphism of another, then the third object of
  the first triangle is a retract of the third object of the other.
* `CategoryTheory.Pretriangulated.ext_of_subset`: a pretriangulation whose distinguished triangles
  are distinguished for a second pretriangulation equals it.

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
