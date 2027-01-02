/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph
-/
module

public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import TauCeti.Algebra.Bialgebra.GroupLike.Descent
import TauCeti.FieldTheory.PurelyInseparable.BaseChange
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Purely inseparable descent of split bialgebras

If the group-like elements of a commutative bialgebra span after a purely inseparable
field extension, each of them descends uniquely, and the original group-like elements
already span. No finite-generation or perfectness hypothesis is required. For coordinate
algebras this says that a group of multiplicative type split by a purely inseparable
extension is already split.

This is the case of descent along an extension with connected tensor square
(`TauCeti.groupLikeBaseChange_bijective_of_connectedSpace_tensorProduct`), because the tensor square
of a purely inseparable extension is a local ring
(`TauCeti.IsPurelyInseparable.isLocalRing_tensorProduct`).

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.18 and Corollary 12.20.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [IsPurelyInseparable k L]
  [CommRing A] [Bialgebra k A]

/-- If a commutative bialgebra splits after a purely inseparable field extension,
its group-like elements descend uniquely. -/
theorem groupLikeBaseChange_bijective_of_isPurelyInseparable
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤) :
    Function.Bijective (groupLikeBaseChange (R := k) (K := L) (A := A)) :=
  -- The tensor square is a local ring, so its spectrum is connected.
  groupLikeBaseChange_bijective_of_connectedSpace_tensorProduct hspan

/-- Spanning by group-like elements descends along a purely inseparable field extension
of a commutative bialgebra. -/
theorem span_groupLike_eq_top_of_isPurelyInseparable
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤) :
    Submodule.span k (Set.range (_root_.GroupLike.val (R := k) (A := A))) = ⊤ :=
  span_groupLike_eq_top_of_surjective
    (groupLikeBaseChange_bijective_of_isPurelyInseparable hspan).surjective hspan

end TauCeti
