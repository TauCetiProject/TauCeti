/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree

/-!
# The parabolic subgroup of a degree

Give the index set `η` of the square matrices over a commutative ring `R` an integer degree
`d : η → ℤ`. The invertible matrices that raise the degree by at least `0`
(`Matrix.RaisesDegree`), so that their entry `(i, j)` vanishes if `d i < d j`, are the block
triangular ones for the reversed order of the degrees. They form a parabolic subgroup of `GL_η(R)`,
the stabiliser of the filtration of `R^η` by the coordinate subspaces of degree at least `k`.

## Main definitions

* `TauCeti.degreeParabolic`: the subgroup of `GL_η(R)` of the matrices that do not lower `d`.

## Main results

* `TauCeti.mem_degreeParabolic_iff`: membership in terms of `Matrix.RaisesDegree`.
-/

public section

open Matrix

namespace TauCeti

variable {R η : Type*} [CommRing R] [Fintype η] [DecidableEq η]

variable (R) in
/-- The **parabolic subgroup of a degree** `d : η → ℤ`: the invertible matrices that do not lower
the degree, that is whose entry `(i, j)` vanishes if `d i < d j`. -/
abbrev degreeParabolic (d : η → ℤ) : Subgroup (GL η R) :=
  blockTriangularGroup R (OrderDual.toDual ∘ d)

/-- An invertible matrix lies in `degreeParabolic R d` exactly when it raises the degree by at
least `0`. -/
theorem mem_degreeParabolic_iff {d : η → ℤ} {g : GL η R} :
    g ∈ degreeParabolic R d ↔ RaisesDegree d 0 g.val := by
  rw [mem_blockTriangularGroup_iff, raisesDegree_zero_iff_blockTriangular]

end TauCeti
