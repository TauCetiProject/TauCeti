/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Karoubi.Basic
import TauCeti.CategoryTheory.Triangulated.OctahedronOfDense
import TauCeti.CategoryTheory.Triangulated.Retract

/-!
# The idempotent completion of a triangulated category

Let `C` be a pretriangulated category. Its idempotent completion `Karoubi C` carries the
pretriangulation of `TauCeti/CategoryTheory/Triangulated/Karoubi/Basic.lean`, whose distinguished
triangles are the retracts of images of distinguished triangles of `C`.

* If `C` is triangulated, so is `Karoubi C` (Balmer–Schlichting). Every object `(X, p)` of
  `Karoubi C` is a retract of the object `X` of `C`
  (`CategoryTheory.Idempotents.Karoubi.retractClosure_essImage_toKaroubi_eq_top`), and
  `toKaroubi C` is full, so this is a case of
  `CategoryTheory.IsTriangulated.of_retractClosure_essImage_eq_top`.
* This pretriangulation is the only one, for the shift of `Karoubi C`, for which `toKaroubi C` is
  a triangulated functor. The distinguished triangles of any such pretriangulation contain the
  images of the distinguished triangles of `C` and are closed under retracts, so they contain the
  distinguished triangles of `Karoubi C`; and a pretriangulation whose distinguished triangles are
  distinguished for another one equals it.

## Main results

* `CategoryTheory.Idempotents.Karoubi.instIsTriangulated`: the idempotent completion of a
  triangulated category is triangulated.
* `CategoryTheory.Idempotents.Karoubi.eq_instPretriangulated`: the pretriangulation of
  `Karoubi C` is the only one for which `toKaroubi C` is a triangulated functor.

## References

* P. Balmer and M. Schlichting, *Idempotent completion of triangulated categories*, J. Algebra
  236 (2001), Theorems 1.5 and 1.12, and the proof of Theorem 1.5 (1.18).
-/

public section

namespace CategoryTheory.Idempotents.Karoubi

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The idempotent completion of a triangulated category is triangulated** (Balmer and
Schlichting): if `C` satisfies the octahedral axiom, so does `Karoubi C`. -/
instance instIsTriangulated [IsTriangulated C] : IsTriangulated (Karoubi C) :=
  .of_retractClosure_essImage_eq_top (toKaroubi C) retractClosure_essImage_toKaroubi_eq_top

/-- **Uniqueness of the pretriangulation of the idempotent completion**: every pretriangulation `P`
of `Karoubi C`, for its shift, for which `toKaroubi C` is a triangulated functor is
`instPretriangulated`. -/
theorem eq_instPretriangulated (P : Pretriangulated (Karoubi C))
    (hP : letI := P; (toKaroubi C).IsTriangulated) : P = instPretriangulated := by
  refine (ext_of_subset fun T hT ↦ ?_).symm
  obtain ⟨D, hD, ⟨r⟩⟩ := (mem_distTriang_iff T).1 hT
  -- Distinguished triangles of `P` are closed under retracts.
  let := P
  exact Pretriangulated.distinguished_of_retract r (hP.map_distinguished D hD)

end CategoryTheory.Idempotents.Karoubi
