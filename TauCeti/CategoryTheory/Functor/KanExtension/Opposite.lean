/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Opposites of pointwise Kan extensions

The opposite of a pointwise left Kan extension of `F` along `L` is a pointwise right Kan extension
of `F.op` along `L.op`, at one object
(`CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.op`) and at all objects
(`CategoryTheory.Functor.LeftExtension.IsPointwiseLeftKanExtension.op`).

## References

* S. Mac Lane, *Categories for the Working Mathematician*, Chapter X (Kan extensions).
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor.LeftExtension

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  {L : C ⥤ D} {F : C ⥤ H} {E : L.LeftExtension F}

/-- If `E` is a pointwise left Kan extension of `F` along `L` at `Y`, then its opposite is a
pointwise right Kan extension of `F.op` along `L.op` at `op Y`. -/
def IsPointwiseLeftKanExtensionAt.op {Y : D} (hE : E.IsPointwiseLeftKanExtensionAt Y) :
    (RightExtension.mk (L := L.op) (F := F.op) E.right.op
      (NatTrans.op E.hom)).IsPointwiseRightKanExtensionAt (.op Y) :=
  IsLimit.ofWhiskerEquivalence (costructuredArrowOpEquivalence L Y) (IsColimit.op hE)

/-- The opposite of a pointwise left Kan extension of `F` along `L` is a pointwise right Kan
extension of `F.op` along `L.op`. -/
def IsPointwiseLeftKanExtension.op (hE : E.IsPointwiseLeftKanExtension) :
    (RightExtension.mk (L := L.op) (F := F.op) E.right.op
      (NatTrans.op E.hom)).IsPointwiseRightKanExtension :=
  fun Y ↦ (hE Y.unop).op

end CategoryTheory.Functor.LeftExtension
