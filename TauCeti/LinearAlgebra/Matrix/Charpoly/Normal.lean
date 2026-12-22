/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Radical.Basic
import Mathlib.Algebra.Polynomial.Smeval
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.Polynomial.Star
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Normal matrices and the radical of the characteristic polynomial

Let `K` be a field with involution such that the conjugate transpose on `Matrix n n K` is proper
(`IsProperStar`: `star M * M = 0` forces `M = 0`), for instance a CM field. Then
a normal matrix `M` is semisimple: the radical of its characteristic polynomial kills it. Indeed
`N`, the value at `M` of this radical, is nilpotent and normal, so `star N * N` is nilpotent and
self-adjoint, hence `0`, hence `N = 0`.

## Main results

* `Matrix.aeval_self_radical_charpoly`: a normal matrix is killed by the radical of its
  characteristic polynomial.
-/

public section

open Polynomial

namespace Matrix

variable {K n : Type*} [Field K] [StarRing K] [DecidableEq K] [Fintype n] [DecidableEq n]
  [IsProperStar (Matrix n n K)]

/-- If the conjugate transpose on `Matrix n n K` is proper, a normal matrix `M` is killed by the
radical of its characteristic polynomial. -/
theorem aeval_self_radical_charpoly (M : Matrix n n K) [IsStarNormal M] :
    aeval M (UniqueFactorizationMonoid.radical M.charpoly) = 0 := by
  set N := aeval M (UniqueFactorizationMonoid.radical M.charpoly) with hN
  obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow M.charpoly_monic.ne_zero
  have hnil : IsNilpotent N := ⟨k, by simpa [hN, aeval_self_charpoly] using map_dvd (aeval M) hk⟩
  have hcomm : Commute (star N) N := by
    rw [hN, Polynomial.star_aeval, aeval_eq_smeval, aeval_eq_smeval]
    exact smeval_commute K _ _ (star_comm_self' M)
  exact star_mul_self_eq_zero.mp <| (IsSelfAdjoint.star_mul_self N).eq_zero_of_isNilpotent
    (hcomm.isNilpotent_mul_left hnil)

end Matrix
