/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# The objects at which a natural transformation is an isomorphism

Let `τ : F ⟶ G` be a natural transformation. We study the property
`CategoryTheory.NatTrans.isoLocus τ` of the objects `X` at which `τ.app X` is an isomorphism.
It is closed under isomorphisms and retracts. If `F` and `G` are triangulated functors and `τ`
commutes with the shifts, then it is a triangulated subcategory, by the five lemma. A comparison
of triangulated functors is therefore an isomorphism on a whole thick subcategory as soon as it is
one on a class of generators.

## Main declarations

* `CategoryTheory.NatTrans.isoLocus`: the objects at which a natural transformation is an
  isomorphism.
* `CategoryTheory.NatTrans.isTriangulated_isoLocus`: it is a triangulated subcategory if the
  functors are triangulated and the transformation commutes with the shifts.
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

/-- The objects at which a natural transformation is an isomorphism. -/
def isoLocus : ObjectProperty C := fun X ↦ IsIso (τ.app X)

/-- An object is in `isoLocus τ` if and only if the component of `τ` there is an isomorphism. -/
@[simp]
lemma isoLocus_iff (X : C) : isoLocus τ X ↔ IsIso (τ.app X) := Iff.rfl

/-- A natural transformation is an isomorphism if and only if its isomorphism locus is
everything. -/
lemma isoLocus_eq_top_iff : isoLocus τ = ⊤ ↔ IsIso τ := by
  rw [isIso_iff_isIso_app, ← top_le_iff]
  exact ⟨fun h X ↦ h X trivial, fun h X _ ↦ h X⟩

instance : (isoLocus τ).IsClosedUnderIsomorphisms where
  of_iso e hX := (isIso_app_iff_of_iso τ e).1 hX

instance : (isoLocus τ).IsStableUnderRetracts where
  of_retract h hY :=
    MorphismProperty.of_retract (P := .isomorphisms D) (NatTrans.retractArrowApp τ h) hY

instance (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A] [F.CommShift A] [G.CommShift A]
    [NatTrans.CommShift τ A] : (isoLocus τ).IsStableUnderShift A where
  isStableUnderShiftBy a :=
    { le_shift X hX := by
        have : IsIso (τ.app X) := hX
        rw [ObjectProperty.prop_shift_iff, isoLocus_iff, NatTrans.app_shift τ a X]
        infer_instance }

section Triangulated

variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
  [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  [NatTrans.CommShift τ ℤ]

/-- The objects at which a transformation of triangulated functors is an isomorphism form a
triangulated subcategory. -/
instance isTriangulated_isoLocus : (isoLocus τ).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C,
    (F.map_isZero (isZero_zero C)).isIso (G.map_isZero (isZero_zero C)) _⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    isIso₂_of_isIso₁₃
      (Triangle.homMk (F.mapTriangle.obj T) (G.mapTriangle.obj T)
        (τ.app _) (τ.app _) (τ.app _) (by simp) (by simp)
        (by simp [NatTrans.shift_app_comm τ 1 T.obj₁]))
      (F.map_distinguished T hT) (G.map_distinguished T hT) h₁ h₃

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

end Triangulated

end CategoryTheory.NatTrans
