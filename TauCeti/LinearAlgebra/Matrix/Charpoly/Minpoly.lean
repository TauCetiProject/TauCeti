/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.FieldTheory.Minpoly.TorsionFree

/-!
# Small factors of the characteristic polynomial

Let `y` be a square matrix over an integrally closed domain `R`. If the matrices
`1, y, …, y ^ (m - 1)` are linearly dependent, then the minimal polynomial of `y` has degree less
than `m` (`TauCeti.minpoly.isIntegrallyClosed_natDegree_lt_of_not_linearIndependent`) and divides
`y.charpoly`, so `y.charpoly` has a monic factor of degree less than `m` that has `y` as a root.
By `Matrix.forall_powMinor_eq_zero_iff`, the linear dependence is equivalent to the vanishing of
the minors `Matrix.powMinor y m a`.

## Main results

* `Matrix.exists_monic_dvd_charpoly_natDegree_lt_and_aeval_eq_zero`: if `1, y, …, y ^ (m - 1)`
  are linearly dependent, then there is a monic factor `p` of `y.charpoly` of degree less than `m`
  with `p(y) = 0` (namely `minpoly R y`).

## Provenance

`Matrix.exists_monic_dvd_charpoly_natDegree_lt_and_aeval_eq_zero` is adapted from
`New.exists_factor_charpoly` in `grh/src/Lib/GaloisRep/KillingPolynomials` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
factor is not stated to be monic and the hypothesis is the vanishing of the minors.
-/

public section

open Polynomial

namespace Matrix

variable {N R : Type*} [Fintype N] [DecidableEq N] [CommRing R] [IsDomain R]
  [IsIntegrallyClosed R]

/-- Over an integrally closed domain, if the matrices `y ^ j` for `j < m` are linearly dependent,
then there is a monic factor `p` of `y.charpoly` of degree less than `m` with `p(y) = 0` (namely
`minpoly R y`). -/
theorem exists_monic_dvd_charpoly_natDegree_lt_and_aeval_eq_zero {y : Matrix N N R} {m : ℕ}
    (hy : ¬LinearIndependent R fun j : Fin m ↦ y ^ (j : ℕ)) :
    ∃ p : R[X], p.Monic ∧ p ∣ y.charpoly ∧ p.natDegree < m ∧ aeval y p = 0 :=
  ⟨minpoly R y, minpoly.monic y.isIntegral,
    (TauCeti.minpoly.isIntegrallyClosed_dvd_iff_of_isTorsionFree y.isIntegral).mpr
      (aeval_self_charpoly y),
    TauCeti.minpoly.isIntegrallyClosed_natDegree_lt_of_not_linearIndependent hy,
    minpoly.aeval R y⟩

end Matrix
