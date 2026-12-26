/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Triangulated envelopes and exact functors

For a class `P` of objects of a pretriangulated category, `P.triangEnvelope` is the triangulated
envelope of `P`: the retracts of the objects that finitely many extensions build from shifts of
objects of `P`. If the category is triangulated, the envelope is closed under cones. If moreover `P`
is not empty, the envelope is the thick subcategory that `P` generates. The envelope of the empty
class is empty. So it is not a thick subcategory, because a thick subcategory contains the zero
objects.

This file proves that an exact functor respects triangulated envelopes. It also proves, for a
triangulated target category, that the images of the objects of a generating class have the same
envelope as the image of the functor.

## Main results

* `CategoryTheory.ObjectProperty.triangEnvelope_bot`: the empty class has empty envelope.
* `CategoryTheory.Functor.triangEnvelope_map_triangEnvelope`: taking the envelope before mapping
  does not change the envelope of the image.
* `CategoryTheory.Functor.triangEnvelope_essImage_eq_map`: if the target category is triangulated
  and `P` is a classical generator of `C`, then the images of the objects of `P` have the same
  triangulated envelope as the image of the functor.
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

namespace ObjectProperty

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- The triangulated envelope of the empty class of objects is empty. It does not contain the zero
objects, so it is not a triangulated subcategory. -/
@[simp]
theorem triangEnvelope_bot : (⊥ : ObjectProperty C).triangEnvelope = ⊥ := by
  simp [triangEnvelope, triangEnvelopeIter]

end ObjectProperty

namespace Functor

open ObjectProperty

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ]
  [F.IsTriangulated]

/-- For an exact functor into a triangulated category, taking the triangulated envelope
before applying the functor does not change the triangulated envelope of the image. -/
theorem triangEnvelope_map_triangEnvelope [CategoryTheory.IsTriangulated D]
    (P : ObjectProperty C) :
    (P.triangEnvelope.map F).triangEnvelope = (P.map F).triangEnvelope := by
  by_cases h : P.Nonempty
  · refine le_antisymm ?_ (monotone_triangEnvelope (map_monotone P.le_triangEnvelope F))
    rw [triangEnvelope_le_iff, map_le_iff, triangEnvelope_le_iff, ← map_le_iff]
    exact (P.map F).le_triangEnvelope
  · rw [P.not_nonempty_iff_eq_bot.mp h, triangEnvelope_bot]

/-- If the triangulated envelope of `P` is all of `C`, then the images of the objects of `P` under
an exact functor have the same triangulated envelope as the image of the functor. -/
theorem triangEnvelope_essImage_eq_map [CategoryTheory.IsTriangulated D] {P : ObjectProperty C}
    (hP : P.IsClassicalTriangulatedGenerator) :
    F.essImage.triangEnvelope = (P.map F).triangEnvelope := by
  rw [← map_top F, ← P.isClassicalTriangulatedGenerator_iff.mp hP,
    F.triangEnvelope_map_triangEnvelope]

end Functor

end CategoryTheory
