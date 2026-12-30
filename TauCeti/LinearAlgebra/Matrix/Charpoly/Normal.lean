/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RingTheory.Radical.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Algebra.Star.Aeval

/-!
# Normal matrices and the radical of the characteristic polynomial

Let `K` be a field with involution such that the conjugate transpose on `Matrix n n K` is proper
(`IsProperStar`: `star M * M = 0` forces `M = 0`), for instance a CM field. Then
a normal matrix `M` is semisimple: the radical of its characteristic polynomial kills it. This is
the case `p = M.charpoly` of `IsStarNormal.aeval_radical_eq_zero`, by the Cayley-Hamilton theorem.

## Main results

* `Matrix.aeval_self_radical_charpoly`: a normal matrix is killed by the radical of its
  characteristic polynomial.
* `Matrix.isSemisimple_toLin'_of_isStarNormal`: a normal matrix is semisimple.
-/

public section

open Polynomial

namespace Matrix

variable {K n : Type*} [Field K] [StarRing K] [Fintype n] [DecidableEq n]
  [IsProperStar (Matrix n n K)]

/-- If the conjugate transpose on `Matrix n n K` is proper, a normal matrix `M` is killed by the
radical of its characteristic polynomial. -/
theorem aeval_self_radical_charpoly [DecidableEq K] (M : Matrix n n K) [IsStarNormal M] :
    aeval M (UniqueFactorizationMonoid.radical M.charpoly) = 0 :=
  IsStarNormal.aeval_radical_eq_zero M.charpoly_monic.ne_zero (aeval_self_charpoly M)

/-- If the conjugate transpose on `Matrix n n K` is proper, a normal matrix is semisimple. -/
theorem isSemisimple_toLin'_of_isStarNormal (M : Matrix n n K) [IsStarNormal M] :
    Module.End.IsSemisimple M.toLin' := by
  classical
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (UniqueFactorizationMonoid.squarefree_radical (a := M.charpoly)) ?_
  rw [toLin'_apply', ← minpoly.dvd_iff, minpoly_mulVecLin, minpoly.dvd_iff]
  exact aeval_self_radical_charpoly M

end Matrix
