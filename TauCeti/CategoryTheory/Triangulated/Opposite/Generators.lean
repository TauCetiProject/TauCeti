/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory
import TauCeti.CategoryTheory.ObjectProperty.Opposite
import TauCeti.CategoryTheory.Triangulated.Generators
import TauCeti.CategoryTheory.Triangulated.Opposite.RightOp

/-!
# Triangulated envelopes and contravariant triangulated functors

Let `F : Cᵒᵖ ⥤ D` be a contravariant triangulated functor. Whether `F` sends the triangulated
envelope of a class `P` of objects into a thick subcategory can be tested on the objects of `P`.

## Main results

* `CategoryTheory.ObjectProperty.op_triangEnvelope_le_inverseImage_iff`: `F` sends the triangulated
  envelope of `P` into a thick subcategory `Q` if and only if it sends `P` into `Q`.
* `CategoryTheory.ObjectProperty.op_triangEnvelope_le_inverseImage_triangEnvelope_iff`: the same for
  the triangulated envelope of a class `Q`, which may be empty.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), proof of Theorem 25.1.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated Pretriangulated.Opposite

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- A contravariant triangulated functor sends the triangulated envelope of `P` into a thick
subcategory `Q` if and only if it sends `P` into `Q`. -/
theorem op_triangEnvelope_le_inverseImage_iff (P : ObjectProperty C) (Q : ObjectProperty D)
    [Q.IsTriangulated] [Q.IsStableUnderRetracts] (F : Cᵒᵖ ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] :
    P.triangEnvelope.op ≤ Q.inverseImage F ↔ P.op ≤ Q.inverseImage F := by
  rw [op_le_inverseImage_iff, op_le_inverseImage_iff, triangEnvelope_le_iff]

/-- A contravariant triangulated functor sends the triangulated envelope of `P` into that of `Q` if
and only if it sends `P` into the triangulated envelope of `Q`. The class `Q` may be empty. -/
theorem op_triangEnvelope_le_inverseImage_triangEnvelope_iff [CategoryTheory.IsTriangulated D]
    (P : ObjectProperty C) (Q : ObjectProperty D) (F : Cᵒᵖ ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] :
    P.triangEnvelope.op ≤ Q.triangEnvelope.inverseImage F ↔
      P.op ≤ Q.triangEnvelope.inverseImage F := by
  by_cases hQ : Q.Nonempty
  · exact P.op_triangEnvelope_le_inverseImage_iff _ F
  · refine ⟨(op_monotone P.le_triangEnvelope).trans, fun h ↦ ?_⟩
    rw [Q.not_nonempty_iff_eq_bot.1 hQ, triangEnvelope_bot] at h ⊢
    have hP : P = ⊥ := le_bot_iff.1 fun X hX ↦ h (.op X) hX
    rw [hP, triangEnvelope_bot]
    exact fun _ hX ↦ hX.elim

end CategoryTheory.ObjectProperty
