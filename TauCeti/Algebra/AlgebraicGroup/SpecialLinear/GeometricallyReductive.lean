/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.GeometricallyReductive
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReductive.Subgroup

/-!
# The special linear group is geometrically reductive

Let `k` be an infinite field of any characteristic. The group `SL_n` over `k` is the kernel of the
determinant, so it is a normal subgroup of `GL_n`. A normal subgroup of a geometrically reductive
group is geometrically reductive (`TauCeti.HopfIdeal.IsNormal.isGeometricallyReductive_quotient`),
so the case of `GL_n` gives that of `SL_n`. In positive characteristic `SL_n` is not linearly
reductive for `2 ≤ n`.

## Main results

* `TauCeti.SpecialLinear.isGeometricallyReductive_coordinateHopfAlgebra`: `SL_n` is geometrically
  reductive.

## References

* W. J. Haboush, *Reductive groups are geometrically reductive*, Annals of Mathematics 102 (1975).
-/

public section

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k] [Infinite k] (n : ℕ)

/-- **`SL_n` is geometrically reductive** over an infinite field of any characteristic. -/
theorem isGeometricallyReductive_coordinateHopfAlgebra :
    Bialgebra.IsGeometricallyReductive k (coordinateHopfAlgebra k n) :=
  (CommHopfAlgCat.isNormal_kernelHopfIdeal _).isGeometricallyReductive_quotient
    GeneralLinear.isGeometricallyReductive_coordinateHopfAlgebra

end TauCeti.SpecialLinear
