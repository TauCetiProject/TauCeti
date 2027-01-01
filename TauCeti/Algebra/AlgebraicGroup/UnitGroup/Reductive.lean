/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
import TauCeti.Algebra.AlgebraicGroup.Reductive.Faithful
import TauCeti.Algebra.AlgebraicGroup.UnitGroup.StandardComodule

/-!
# The unit group of a semisimple algebra is reductive

Let `A` be a finite-dimensional semisimple algebra over a field `k` of characteristic zero. Its
affine group of units `GL₁(A)` is connected, and its standard representation on `A` is faithful and
completely reducible, so `GL₁(A)` is reductive.

In characteristic `p` this fails for a purely inseparable field extension `A` of `k`.

## Main results

* `TauCeti.UnitGroup.reductive_coordinateHopfAlgebra`: `GL₁(A)` is reductive.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§19.b and 22.d.
-/

public section

namespace TauCeti.UnitGroup

universe u

attribute [local instance] standardComodule

/-- **The unit group of a semisimple algebra over a field of characteristic zero is reductive.** -/
theorem reductive_coordinateHopfAlgebra (k A : Type u) [Field k] [CharZero k] [Ring A]
    [Algebra k A] [Module.Finite k A] [IsSemisimpleRing A] :
    reductiveCommHopfAlgProperty k (.of k (coordinateHopfAlgebra k A)) :=
  reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible _
    (geometricallyConnected_coordinateHopfAlgebra k A) (isFaithful_standardComodule k A)
    (isCompletelyReducible_standardComodule k A)

end TauCeti.UnitGroup
