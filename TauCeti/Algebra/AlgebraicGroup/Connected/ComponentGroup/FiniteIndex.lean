/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Basic

/-!
# The rational points of the identity component have finite index

Let `G` be an affine group scheme of finite type over a field `k`. Two rational points of `G` in
the same connected component differ by a rational point of the identity component `G⁰`, and `G` has
finitely many components. So `G⁰(k)` has finite index in `G(k)`, for every field `k`; when `k` is
not algebraically closed, a component of `G` need not contain a rational point.

## Main results

* `TauCeti.FiniteTypeCommHopfAlgCat.finiteIndex_identityComponentPoints`: the subgroup `G⁰(k)` of
  `G(k)` has finite index.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- **The rational points of the identity component of an affine group of finite type over a field
form a subgroup of finite index**, since the quotient embeds in the finite set of connected
components. -/
instance finiteIndex_identityComponentPoints (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (CommHopfAlgCat.quotientPointsSubgroup H.obj
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H))
        (CommAlgCat.of k k)).FiniteIndex :=
  -- `componentGroupPoints H` is this quotient group, bundled as an object of `GrpCat`.
  have : Finite (HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k) ⧸
      CommHopfAlgCat.quotientPointsSubgroup H.obj
        (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)) (CommAlgCat.of k k)) :=
    inferInstanceAs (Finite (componentGroupPoints H))
  Subgroup.finiteIndex_of_finite_quotient

end TauCeti.FiniteTypeCommHopfAlgCat
