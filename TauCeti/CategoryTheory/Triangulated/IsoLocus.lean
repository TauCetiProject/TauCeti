/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import TauCeti.CategoryTheory.NatTrans.IsoLocus

/-!
# The isomorphism locus of a transformation of triangulated functors

Let `τ : F ⟶ G` be a transformation of triangulated functors that commutes with the shifts. The
objects at which `τ` is an isomorphism form a triangulated subcategory. A comparison of triangulated
functors is therefore an isomorphism on a whole thick subcategory as soon as it is one on a class of
generators.

## Main results

* `CategoryTheory.NatTrans.isTriangulated_isoLocus`: the isomorphism locus is a triangulated
  subcategory.
* `CategoryTheory.NatTrans.triangEnvelope_le_isoLocus_iff`: the transformation is an isomorphism
  on the triangulated envelope of `P` if and only if it is one on `P`.
* `CategoryTheory.NatTrans.isIso_of_isClassicalTriangulatedGenerator`: a transformation that is an
  isomorphism on a classical generator is an isomorphism.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), proof of Theorem 25.1.
* A. Neeman, *Triangulated categories*, Annals of Mathematics Studies 148 (2001), Section 1.5.
-/

public section

namespace CategoryTheory.NatTrans

open Limits Pretriangulated
open scoped ZeroObject

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (τ : F ⟶ G)
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
  [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  [NatTrans.CommShift τ ℤ]

/-- The objects at which a transformation of triangulated functors is an isomorphism form a
triangulated subcategory. -/
instance isTriangulated_isoLocus : (isoLocus τ).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, (isoLocus_iff τ _).2 <|
    (F.map_isZero (isZero_zero C)).isIso (G.map_isZero (isZero_zero C)) _⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ (isoLocus_iff τ _).2 <|
    isIso₂_of_isIso₁₃
      (Triangle.homMk (F.mapTriangle.obj T) (G.mapTriangle.obj T)
        (τ.app _) (τ.app _) (τ.app _) (by simp) (by simp)
        (by simp [NatTrans.shift_app_comm τ 1 T.obj₁]))
      (F.map_distinguished T hT) (G.map_distinguished T hT)
      ((isoLocus_iff τ _).1 h₁) ((isoLocus_iff τ _).1 h₃)

/-- A transformation of triangulated functors is an isomorphism on the triangulated envelope of a
class of objects if and only if it is an isomorphism on the class. -/
theorem triangEnvelope_le_isoLocus_iff {P : ObjectProperty C} :
    P.triangEnvelope ≤ isoLocus τ ↔ P ≤ isoLocus τ :=
  P.triangEnvelope_le_iff

/-- A transformation of triangulated functors that is an isomorphism on a classical generator is
an isomorphism. -/
theorem isIso_of_isClassicalTriangulatedGenerator {P : ObjectProperty C}
    (hP : P.IsClassicalTriangulatedGenerator) (h : P ≤ isoLocus τ) : IsIso τ := by
  rw [← isoLocus_eq_top_iff, ← top_le_iff,
    ← P.isClassicalTriangulatedGenerator_iff.1 hP]
  exact (triangEnvelope_le_isoLocus_iff τ).2 h

end CategoryTheory.NatTrans
