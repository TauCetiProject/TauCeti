module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation

/-!
# Power minors and characteristic-polynomial factors of matrices

For a square matrix `y : Matrix N N R` over a commutative ring `R`, `Matrix.powMinor y m a` is the
`m × m` determinant whose `(i, j)` entry is `(y ^ j) (a i).fst (a i).snd`.

## Main definitions

* `Matrix.powMinor`: the `m × m` minor of the first `m` powers `1, y, …, y ^ (m - 1)` at a family
  of matrix positions `a : Fin m → N × N`.

## Main results

* `Matrix.map_powMinor`: a ring homomorphism `φ : R →+* S` commutes with `Matrix.powMinor`.
* `Matrix.exists_monic_dvd_charpoly_of_powMinor_eq_zero`: over an integrally closed domain `R`,
  if all `m × m` power minors of `y` vanish, then `y.charpoly` has a monic factor `p : R[X]` of
  degree `< m` with `p.aeval y = 0`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/GaloisRep/KillingPolynomials.lean`
(`New.powMinor`, `New.map_powMinor`, `New.exists_factor_charpoly`).
-/

public section

namespace Matrix

open Polynomial

variable {N R : Type*} [Fintype N] [DecidableEq N] [CommRing R]

/-- The `m × m` minor of the first `m` powers `1, y, …, y ^ (m - 1)` of a matrix `y` evaluated at
the matrix positions `a : Fin m → N × N`. -/
noncomputable def powMinor (y : Matrix N N R) (m : ℕ) (a : Fin m → N × N) : R :=
  (Matrix.of (flip (fun j : Fin m ↦ Function.uncurry (y ^ j.val)) ∘ a)).det

/-- Applying a ring homomorphism `φ : R →+* S` entrywise to `y` commutes with `Matrix.powMinor`. -/
@[simp]
theorem map_powMinor {S : Type*} [CommRing S] (y : Matrix N N R) (m : ℕ)
    (a : Fin m → N × N) (φ : R →+* S) :
    φ (y.powMinor m a) = (y.map φ).powMinor m a := by
  have h_pow (j : ℕ) : (y.map φ) ^ j = (y ^ j).map φ := (map_pow φ.mapMatrix y j).symm
  rw [powMinor, powMinor, RingHom.map_det]
  congr 1
  ext i j
  simp [h_pow, flip, Function.uncurry]

/-- If `y` is a square matrix over an integrally closed domain `R` and all `m × m` minors
`y.powMinor m a` of its first `m` powers vanish, then `y.charpoly` has a monic factor `p : R[X]`
of degree `< m` that annihilates `y`. -/
theorem exists_monic_dvd_charpoly_of_powMinor_eq_zero [IsDomain R] [IsIntegrallyClosed R]
    {y : Matrix N N R} {m : ℕ} (h_minor : ∀ a : Fin m → N × N, y.powMinor m a = 0) :
    ∃ p : R[X], p.Monic ∧ p ∣ y.charpoly ∧ p.natDegree < m ∧ Polynomial.aeval y p = 0 := by
  let F := FractionRing R
  let z : Matrix N N F := y.map (algebraMap R F)
  have h_lt : (minpoly F z).natDegree < m := by
    by_contra h_ge
    have h_le : m ≤ (minpoly F z).natDegree := not_lt.mp h_ge
    have hz_minor (a : Fin m → N × N) :
        (Matrix.of (flip (fun j : Fin m ↦ Function.uncurry (z ^ j.val)) ∘ a)).det = 0 := by
      change z.powMinor m a = 0
      rw [← map_powMinor y m a (algebraMap R F), h_minor a, map_zero]
    have h_pow : LinearIndependent F fun j : Fin m ↦ z ^ j.val := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      let q : F[X] := ∑ i : Fin m, C (c i) * X ^ i.val
      have hq_eval : Polynomial.aeval z q = 0 := by
        simpa [q, map_sum, Algebra.smul_def] using hc
      have hq_zero : q = 0 := by
        by_contra hq_ne
        have h_dvd := minpoly.dvd F z hq_eval
        have h_deg : q.natDegree < m := by
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨Nat.pos_of_ne_zero (Fin.pos j).ne', fun i _ ↦ ?_⟩
          exact (Polynomial.natDegree_C_mul_X_pow_le (c i) i.val).trans_lt i.isLt
        exact not_lt_of_ge (h_le.trans (Polynomial.natDegree_le_of_dvd h_dvd hq_ne)) h_deg
      simpa [q, Fin.val_inj] using congrArg (fun f : F[X] ↦ f.coeff j.val) hq_zero
    have h_uncurry : LinearIndependent F fun j : Fin m ↦ Function.uncurry (z ^ j.val) :=
      h_pow.map' (LinearEquiv.curry (R := F) (M := F) (V := N) (V₂ := N)).symm.toLinearMap
        (LinearEquiv.ker _)
    exact TauCeti.det_eval_eq_zero_iff_not_linearIndependent.mp hz_minor h_uncurry
  have h_monic : (minpoly F z).Monic := minpoly.monic z.isIntegral
  have h_dvd : minpoly F z ∣ y.charpoly.map (algebraMap R F) :=
    z.minpoly_dvd_charpoly.trans (Matrix.charpoly_map y (algebraMap R F)).dvd
  have h_lifts : minpoly F z ∈ Polynomial.lifts (algebraMap R F) := by
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F y.charpoly_monic h_dvd
    exact (Polynomial.mem_lifts _).mpr ⟨g, by simpa [h_monic.leadingCoeff] using hg⟩
  obtain ⟨p, hp, hp_deg, hp_monic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic h_lifts h_monic
  have hp_dvd : p ∣ y.charpoly :=
    (Polynomial.map_dvd_map (algebraMap R F) (IsFractionRing.injective R F) hp_monic).mp
      (by rwa [hp])
  have hz_root : (Polynomial.aeval y p).map (algebraMap R F) = 0 := by
    have h1 : (Algebra.ofId R F).mapMatrix (Polynomial.aeval y p) =
        Polynomial.aeval z (p.map (algebraMap R F)) := by
      rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_map_algebraMap]
      rfl
    simpa [hp, minpoly.aeval, Algebra.ofId] using h1
  exact ⟨p, hp_monic, hp_dvd, hp_deg.symm ▸ h_lt,
    Matrix.map_injective (IsFractionRing.injective R F) (by simpa using hz_root)⟩

end Matrix

end
