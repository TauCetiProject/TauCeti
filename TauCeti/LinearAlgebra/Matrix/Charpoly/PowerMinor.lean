/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.PowerBasis
import TauCeti.FieldTheory.Minpoly.TorsionFree
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation

/-!
# Minors of the first powers of a matrix and factors of the characteristic polynomial

For a square matrix `y` over a commutative ring, `Matrix.powMinor y m a` is the minor, at the
rows `a 0, …, a (m - 1)` of `N × N`, of the matrix whose column `j < m` lists the entries of
`y ^ j`. Over a field, all these minors vanish exactly when `1, y, …, y ^ (m - 1)` are linearly
dependent.

## Main results

* `Matrix.powMinor_def`: unfolding lemma for `powMinor` as a determinant.
* `Matrix.map_powMinor`: ring homomorphisms commute with `powMinor`.
* `Matrix.powMinor_eq_zero_iff_not_linearIndependent`: over a field, all order-`m` minors vanish
  if and only if `1, y, …, y ^ (m - 1)` are linearly dependent.
* `Matrix.exists_dvd_charpoly_aeval_eq_zero_of_powMinor_eq_zero`: over an integrally closed domain,
  if all minors of order `m` vanish, then the characteristic polynomial of `y` is divisible by a
  monic polynomial of degree less than `m` that annihilates `y`.

## Provenance

`Matrix.powMinor`, `Matrix.map_powMinor` and
`Matrix.exists_dvd_charpoly_aeval_eq_zero_of_powMinor_eq_zero` adapt `New.powMinor`,
`New.map_powMinor` and `New.exists_factor_charpoly` in `src/Lib/GaloisRep/KillingPolynomials.lean`
in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC).

## Implementation notes

Contrapositively, if no monic divisor of `y.charpoly` of degree less than `m` annihilates `y`,
then some order-`m` minor `powMinor y m a` is nonzero.
-/

public section

open Matrix Polynomial

namespace Matrix

variable {N R S : Type*} [Fintype N] [DecidableEq N] [CommRing R] [CommRing S] {m : ℕ}
  (y : Matrix N N R)

/-- The minor of order `m`, at the rows `a 0, …, a (m - 1)`, of the matrix with rows indexed by
`N × N` whose column `j < m` lists the entries of the square matrix `y ^ j`: its entry at `(i, j)`
is the entry of `y ^ j` at the place `a i`. -/
noncomputable def powMinor (m : ℕ) (a : Fin m → N × N) : R :=
  (of fun i j : Fin m ↦ (y ^ (j : ℕ)) (a i).fst (a i).snd).det

/-- Unfolding lemma expressing `powMinor y m a` as a determinant. -/
lemma powMinor_def (a : Fin m → N × N) :
    powMinor y m a = (of fun i j : Fin m ↦ (y ^ (j : ℕ)) (a i).fst (a i).snd).det := by
  rfl

/-- A ring homomorphism `φ` takes `powMinor y m a` to `powMinor (y.map φ) m a`. -/
@[simp]
lemma map_powMinor (a : Fin m → N × N) (φ : R →+* S) :
    φ (powMinor y m a) = powMinor (y.map φ) m a := by
  have h_pow (j : ℕ) : y.map φ ^ j = (y ^ j).map φ := (map_pow φ.mapMatrix y j).symm
  rw [powMinor_def, powMinor_def, RingHom.map_det]
  congr 1
  ext i j
  simp [h_pow]

/-- Over a field, all order-`m` minors `powMinor y m a` vanish if and only if the first `m` powers
`1, y, …, y ^ (m - 1)` are linearly dependent. -/
lemma powMinor_eq_zero_iff_not_linearIndependent {K : Type*} [Field K] (y : Matrix N N K) :
    (∀ a : Fin m → N × N, powMinor y m a = 0) ↔
      ¬LinearIndependent K (fun j : Fin m ↦ y ^ (j : ℕ)) := by
  let e : Matrix N N K ≃ₗ[K] (N × N → K) :=
    { toFun A p := A p.fst p.snd
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f := of fun i j ↦ f (i, j)
      left_inv _ := rfl
      right_inv _ := rfl }
  have he (A : Matrix N N K) (p : N × N) : e A p = A p.fst p.snd := rfl
  have h_eq (a : Fin m → N × N) :
      powMinor y m a = (of (flip (fun j : Fin m ↦ e (y ^ (j : ℕ))) ∘ a)).det := by
    rw [powMinor_def]
    refine congrArg Matrix.det ?_
    ext i j
    simp [flip, he]
  simp_rw [h_eq, TauCeti.det_eval_eq_zero_iff_not_linearIndependent]
  exact not_congr (e.toLinearMap.linearIndependent_iff e.ker)

/-- Let `y` be a square matrix over an integrally closed domain `R`. If all minors
`powMinor y m a` of its first `m` powers vanish, then `y.charpoly` is divisible by a monic
polynomial `p` of degree less than `m` with `p(y) = 0`. -/
lemma exists_dvd_charpoly_aeval_eq_zero_of_powMinor_eq_zero [IsDomain R] [IsIntegrallyClosed R]
    (h_minor : ∀ a : Fin m → N × N, powMinor y m a = 0) :
    ∃ p : R[X], p.Monic ∧ p ∣ y.charpoly ∧ p.natDegree < m ∧ p.aeval y = 0 := by
  let F : Type _ := FractionRing R
  let z : Matrix N N F := y.map (algebraMap R F)
  have h_lt : (minpoly F z).natDegree < m := by
    by_contra! h_le
    have hz_minor (a : Fin m → N × N) : powMinor z m a = 0 := by
      rw [← map_powMinor y a, h_minor a, map_zero]
    have h_pow : LinearIndependent F fun j : Fin m ↦ z ^ (j : ℕ) :=
      (linearIndependent_pow z).comp (Fin.castLE h_le) (Fin.castLE_injective h_le)
    exact (powMinor_eq_zero_iff_not_linearIndependent z).mp hz_minor h_pow
  have h_inj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hz : (Algebra.ofId R F).mapMatrix y = z := by
    ext i j
    simp [z]
  have h_map : minpoly F z = (minpoly R y).map (algebraMap R F) := by
    rw [← hz]
    exact TauCeti.minpoly.isIntegrallyClosed_eq_field_fractions_of_injective F
      (Algebra.ofId R F).mapMatrix (Matrix.map_injective h_inj) (Matrix.isIntegral y)
  refine ⟨minpoly R y, minpoly.monic (Matrix.isIntegral y),
    TauCeti.minpoly.isIntegrallyClosed_dvd_of_isTorsionFree (Matrix.isIntegral y)
      y.aeval_self_charpoly,
    ?_, minpoly.aeval R y⟩
  rwa [h_map, natDegree_map_eq_of_injective h_inj] at h_lt

end Matrix
