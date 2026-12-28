/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Triangulated.HomExact

/-!
# Morphisms of distinguished triangles determined by their middle component

Let `T` and `T'` be distinguished triangles such that every morphism `T.obj₁⟦1⟧ ⟶ T'.obj₃`
vanishes. A morphism of triangles `T ⟶ T'` is then determined by its component `T.obj₂ ⟶ T'.obj₂`,
and a morphism `f : T.obj₂ ⟶ T'.obj₂` is the middle component of a morphism of triangles as soon
as the composite `T.obj₁ ⟶ T.obj₂ ⟶ T'.obj₂ ⟶ T'.obj₃` vanishes.

This gives functoriality in the middle object for any class of distinguished triangles such that
every morphism from the first object of a triangle of the class, or from its shift by `1`, to the
third object of a triangle of the class vanishes. Examples are the truncation triangles of
t-structures and the triangles of a Bousfield localization.

The uniqueness and existence arguments generalize those of Mathlib's
`CategoryTheory.Triangulated.TStructure.triangle_map_ext` and
`CategoryTheory.Triangulated.TStructure.triangle_map_exists` for t-structures.

## Main results

* `CategoryTheory.Pretriangulated.triangle_map_ext`: uniqueness.
* `CategoryTheory.Pretriangulated.existsUnique_triangle_map`: existence and uniqueness.

## References

* A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  Proposition 1.1.9.
-/

public section

namespace CategoryTheory.Pretriangulated

open Limits

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T T' : Triangle C}
  (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
  (h : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ T'.obj₃, g = 0)

include hT hT' h

/-- If every morphism `T.obj₁⟦1⟧ ⟶ T'.obj₃` vanishes, two morphisms of distinguished triangles
`T ⟶ T'` with the same middle component are equal. -/
theorem triangle_map_ext {φ ψ : T ⟶ T'} (hφ : φ.hom₂ = ψ.hom₂) : φ = ψ := by
  ext
  · exact T'.comp_mor₁_injective hT'
      ((forall_shift_hom_eq_zero_iff _ _ (add_neg_cancel (1 : ℤ))).1 h)
      (by simp [← TriangleMorphism.comm₁, hφ])
  · exact hφ
  · exact T.mor₂_comp_injective hT h (by simp [TriangleMorphism.comm₂, hφ])

/-- Let `f : T.obj₂ ⟶ T'.obj₂` be a morphism between the middle objects of distinguished triangles
whose composite `T.obj₁ ⟶ T.obj₂ ⟶ T'.obj₂ ⟶ T'.obj₃` vanishes. If every morphism
`T.obj₁⟦1⟧ ⟶ T'.obj₃` vanishes, then `f` extends uniquely to a morphism of triangles. -/
theorem existsUnique_triangle_map (f : T.obj₂ ⟶ T'.obj₂) (hf : T.mor₁ ≫ f ≫ T'.mor₂ = 0) :
    ∃! φ : T ⟶ T', φ.hom₂ = f := by
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ T' hT' (T.mor₁ ≫ f) (by rwa [Category.assoc])
  obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism T T' hT hT' a f ha
  exact ⟨⟨a, f, c, ha, hc₂, hc₃⟩, rfl, fun ψ hψ ↦ triangle_map_ext hT hT' h hψ⟩

end CategoryTheory.Pretriangulated
