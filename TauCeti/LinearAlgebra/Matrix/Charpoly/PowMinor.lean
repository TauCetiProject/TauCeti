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
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.PowMinor

/-!
# Small factors of the characteristic polynomial

Let `y` be a square matrix over an integrally closed domain `R`. The minimal polynomial of `y`
over `R` divides every polynomial that has `y` as a root. If the matrices `1, y, …, y ^ (m - 1)`
are linearly dependent, then it has degree less than `m`; in particular `y.charpoly` has a monic
factor of degree less than `m` that has `y` as a root. By `Matrix.forall_powMinor_eq_zero_iff`,
the linear dependence is equivalent to the vanishing of the minors `Matrix.powMinor y m a`.

## Main results

* `Matrix.minpoly_dvd_iff_aeval_eq_zero`: over an integrally closed domain, `minpoly R y`
  divides `q` if and only if `q(y) = 0`.
* `Matrix.natDegree_minpoly_lt_of_not_linearIndependent`: if `1, y, …, y ^ (m - 1)` are linearly
  dependent, then `minpoly R y` has degree less than `m`.
* `Matrix.exists_monic_dvd_charpoly_natDegree_lt_and_aeval_eq_zero`: if `1, y, …, y ^ (m - 1)`
  are linearly dependent, then a monic factor of `y.charpoly` of degree less than `m` has `y` as
  a root.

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

/-- Over an integrally closed domain, the minimal polynomial of a square matrix `y` divides a
polynomial `q` if and only if `q(y) = 0`. -/
theorem minpoly_dvd_iff_aeval_eq_zero (y : Matrix N N R) (q : R[X]) :
    minpoly R y ∣ q ↔ aeval y q = 0 :=
  ⟨fun ⟨r, hr⟩ ↦ by rw [hr, map_mul, minpoly.aeval, zero_mul],
    TauCeti.minpoly.isIntegrallyClosed_dvd_of_isTorsionFree y.isIntegral⟩

/-- Over an integrally closed domain, if the matrices `y ^ j` for `j < m` are linearly dependent,
then the minimal polynomial of `y` has degree less than `m`. -/
theorem natDegree_minpoly_lt_of_not_linearIndependent {y : Matrix N N R} {m : ℕ}
    (hy : ¬LinearIndependent R fun j : Fin m ↦ y ^ (j : ℕ)) : (minpoly R y).natDegree < m := by
  let F := FractionRing R
  let φ : Matrix N N R →ₐ[R] Matrix N N F := (Algebra.ofId R F).mapMatrix
  have hφ : φ y = y.map (algebraMap R F) := by
    rw [AlgHom.mapMatrix_apply]
    exact congrArg y.map (funext (Algebra.ofId_apply F))
  -- The minimal polynomial of `y` over `F` is the image of that over `R`.
  have h_deg : (minpoly F (φ y)).natDegree = (minpoly R y).natDegree := by
    rw [TauCeti.minpoly.isIntegrallyClosed_eq_field_fractions_of_injective F φ
      (map_injective (IsFractionRing.injective R F)) y.isIntegral,
      natDegree_map_eq_of_injective (IsFractionRing.injective R F)]
  by_contra! h_le
  -- Over `F` the matrices `(φ y) ^ j`, `j < m`, are linearly independent.
  have hz := (linearIndependent_pow (φ y)).comp (Fin.castLE (h_deg ▸ h_le))
    (Fin.castLE_injective _)
  refine hy ((linearIndependent_powRows_row_iff y m).mp
    (linearIndependent_row_of_map (algebraMap R F) ?_))
  rw [← powRows_map, linearIndependent_powRows_row_iff, ← hφ]
  simpa [Function.comp_def] using hz

/-- Over an integrally closed domain, if the matrices `y ^ j` for `j < m` are linearly dependent,
then a monic factor `p` of `y.charpoly` of degree less than `m` satisfies `p(y) = 0`. -/
theorem exists_monic_dvd_charpoly_natDegree_lt_and_aeval_eq_zero {y : Matrix N N R} {m : ℕ}
    (hy : ¬LinearIndependent R fun j : Fin m ↦ y ^ (j : ℕ)) :
    ∃ p : R[X], p.Monic ∧ p ∣ y.charpoly ∧ p.natDegree < m ∧ aeval y p = 0 :=
  ⟨minpoly R y, minpoly.monic y.isIntegral,
    (minpoly_dvd_iff_aeval_eq_zero y _).mpr (aeval_self_charpoly y),
    natDegree_minpoly_lt_of_not_linearIndependent hy, minpoly.aeval R y⟩

end Matrix
