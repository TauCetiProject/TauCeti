/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.LinearAlgebra.LinearIndependent.Evaluation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerBasis

/-!
# Minors of the first powers of a matrix and factors of the characteristic polynomial

For a square matrix `y` over a commutative ring, `Matrix.powMinor y m a` is the minor, at the
rows `a 0, …, a (m - 1)` of `N × N`, of the matrix whose column `j < m` lists the entries of
`y ^ j`. Over a field, all these minors vanish exactly when `1, y, …, y ^ (m - 1)` are linearly
dependent.

## Main results

* `Matrix.map_powMinor`: ring homomorphisms commute with `powMinor`.
* `Matrix.exists_factor_charpoly`: over an integrally closed domain, if all minors of order `m`
  vanish, then the characteristic polynomial of `y` has a factor of degree less than `m` that
  annihilates `y`.

## Provenance

`Matrix.powMinor`, `Matrix.map_powMinor` and `Matrix.exists_factor_charpoly` adapt `New.powMinor`,
`New.map_powMinor` and `New.exists_factor_charpoly` in `src/Lib/GaloisRep/KillingPolynomials.lean`
in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC).

## References

This is the first step of the standard argument that a matrix killed by no polynomial of small
degree has its characteristic polynomial as minimal polynomial, via Gauss's lemma.
-/

public section

open Matrix Polynomial Function

namespace Matrix

variable {N R S : Type*} [Fintype N] [DecidableEq N] [CommRing R] [CommRing S] {m : ℕ}
  (y : Matrix N N R)

/-- The minor of order `m`, at the rows `a 0, …, a (m - 1)`, of the matrix with rows indexed by
`N × N` whose column `j < m` lists the entries of the square matrix `y ^ j`: its entry at `(i, j)`
is the entry of `y ^ j` at the place `a i`. -/
noncomputable abbrev powMinor (m : ℕ) (a : Fin m → N × N) : R :=
  (of (flip (fun j : Fin m ↦ uncurry (y ^ j.val)) ∘ a)).det

/-- A ring homomorphism `φ` takes `powMinor y m a` to `powMinor (y.map φ) m a`. -/
@[simp]
lemma map_powMinor (a : Fin m → N × N) (φ : R →+* S) :
    φ (powMinor y m a) = powMinor (y.map φ) m a := by
  have h_pow (j : ℕ) : y.map φ ^ j = (y ^ j).map φ := (map_pow φ.mapMatrix y j).symm
  rw [powMinor, powMinor, RingHom.map_det]
  congr 1
  ext i j
  simp [h_pow, flip, uncurry]

/-- Let `y` be a square matrix over an integrally closed domain `R`. If all minors
`powMinor y m a` of its first `m` powers vanish, then `y.charpoly = p * q` with `p` of degree less
than `m` and `p(y) = 0`. -/
lemma exists_factor_charpoly [IsDomain R] [IsIntegrallyClosed R]
    (h_minor : ∀ a : Fin m → N × N, powMinor y m a = 0) :
    ∃ p q : R[X], y.charpoly = p * q ∧ p.natDegree < m ∧ p.aeval y = 0 := by
  -- Over the fraction field the first `m` powers of `y` are dependent.
  let F : Type _ := FractionRing R
  let z : Matrix N N F := y.map (algebraMap R F)
  have h_lt : (minpoly F z).natDegree < m := by
    by_contra! h_le
    have hz_minor (a : Fin m → N × N) : powMinor z m a = 0 := by
      rw [← map_powMinor y a, h_minor a, map_zero]
    have h_pow : LinearIndependent F fun j : Fin m ↦ z ^ (j : ℕ) :=
      (linearIndependent_pow z).comp (Fin.castLE h_le) (Fin.castLE_injective h_le)
    exact (TauCeti.det_eval_eq_zero_iff_not_linearIndependent.mp hz_minor)
      (h_pow.of_comp (LinearEquiv.curry (R := F) (M := F) (V := N) (V₂ := N)).toLinearMap)
  -- By Gauss's lemma the minimal polynomial comes from a monic factor `p` of `y.charpoly`.
  have h_monic : (minpoly F z).Monic := minpoly.monic z.isIntegral
  have h_dvd : minpoly F z ∣ y.charpoly.map (algebraMap R F) :=
    z.minpoly_dvd_charpoly.trans (charpoly_map y (algebraMap R F)).dvd
  have h_lifts : minpoly F z ∈ lifts (algebraMap R F) := by
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F y.charpoly_monic h_dvd
    exact (mem_lifts _).mpr ⟨g, by simpa [h_monic.leadingCoeff] using hg⟩
  obtain ⟨p, hp, hp_deg, hp_monic⟩ := lifts_and_natDegree_eq_and_monic h_lifts h_monic
  have h_inj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  obtain ⟨q, hq⟩ : p ∣ y.charpoly := (map_dvd_map _ h_inj hp_monic).mp (by rwa [hp])
  -- The image of `p(y)` over `F` is `p(z)`, a value of the minimal polynomial of `z`.
  have hz_root : (Algebra.ofId R F).mapMatrix (aeval y p) = 0 := by
    rw [← aeval_algHom_apply, ← Polynomial.aeval_map_algebraMap F, hp]
    exact minpoly.aeval F z
  exact ⟨p, q, hq, by lia, Matrix.map_injective h_inj (by simpa [Algebra.ofId] using hz_root)⟩

end Matrix
