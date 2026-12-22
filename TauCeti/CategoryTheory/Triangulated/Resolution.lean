/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts.Retract
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift

/-!
# Generation bounds from finite resolutions

Suppose a functor sends short exact sequences to distinguished triangles. A resolution
of length `n` by objects whose images have level zero then gives level at most `n` for
the image of its target. The two orientations use rotation and inverse rotation.
Here level zero allows shifts, finite sums and retracts of a generator.
-/

public section

namespace CategoryTheory.Functor

open ObjectProperty Limits Pretriangulated Opposite TauCeti

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A functor preserving finite products sends summands of finite sums of an object
to level zero of the triangulated envelope of its image. -/
theorem additiveClosure_le_inverseImage_triangEnvelopeIter_zero
    [Preadditive C] [HasFiniteBiproducts C]
    (F : C ⥤ D) [PreservesFiniteProducts F] (X : C) :
    additiveClosure X ≤ ((singleton (F.obj X)).triangEnvelopeIter 0).inverseImage F := by
  let P := singleton (F.obj X)
  have : (P.triangEnvelopeIter 0).IsClosedUnderFiniteProducts := by
    rw [triangEnvelopeIter_zero]
    exact IsClosedUnderFiniteProducts.mk'
  rw [additiveClosure_le_iff]
  exact P.le_triangEnvelopeIter 0 _ (by simp [P])

variable [HasZeroMorphisms C] {P : ObjectProperty C} {Q : ObjectProperty D}
  (F : C ⥤ D)
  (hF : ∀ S : ShortComplex C, S.ShortExact →
    ∃ δ : F.obj S.X₃ ⟶ (F.obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (F.map S.f) (F.map S.g) δ ∈ distTriang D)
  (hP : P ≤ (Q.triangEnvelopeIter 0).inverseImage F)

include hF hP in
/-- Each step of a relative resolution costs at most one extension after applying
a functor taking short exact sequences to distinguished triangles. -/
theorem prop_triangEnvelopeIter_obj_of_hasFiniteResolutionOfLength {n : ℕ} {X : C}
    (h : P.hasFiniteResolutionOfLength n X) : Q.triangEnvelopeIter n (F.obj X) := by
  induction h with
  | zero X hX => exact hP X hX
  | succ S n hS h₂ _ ih =>
    obtain ⟨δ, hδ⟩ := hF S hS
    rw [triangEnvelopeIter_succ, ← triangEnvelopeIter_zero]
    exact le_retractClosure _ _ ⟨_, _, _, _, _, rot_of_distTriang _ hδ, hP _ h₂,
      (Q.triangEnvelopeIter n).le_shift (1 : ℤ) _ ih⟩

include hF hP in
/-- In a triangulated target, a relative coresolution of length `n` by objects whose
images have level zero puts the image of the coresolved object in level `n`. -/
theorem prop_triangEnvelopeIter_obj_unop_of_hasFiniteCoresolutionOfLength
    [CategoryTheory.IsTriangulated D]
    {n : ℕ} {X : Cᵒᵖ} (h : P.op.hasFiniteResolutionOfLength n X) :
    Q.triangEnvelopeIter n (F.obj X.unop) := by
  induction h with
  | zero X hX => exact hP X.unop hX
  | succ S n hS h₂ _ ih =>
    obtain ⟨δ, hδ⟩ := hF S.unop hS.unop
    rw [triangEnvelopeIter_succ', ← triangEnvelopeIter_zero]
    exact le_retractClosure _ _ ⟨_, _, _, _, _, inv_rot_of_distTriang _ hδ,
      (Q.triangEnvelopeIter n).le_shift (-1 : ℤ) _ ih, hP _ h₂⟩

end CategoryTheory.Functor
