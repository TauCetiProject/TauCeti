/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Hankel determinants with the last column shifted

For a sequence `m : ℕ → R` over a commutative ring, `Δ'_n` is the determinant of the `n × n` Hankel
matrix `(m (i + j))_{i,j<n}` after its last column `(m (i + n - 1))_i` is replaced by the next
one, `(m (i + n))_i`; by convention `Δ'₀ = 0`. Together with the Hankel determinant `Δ_n` it gives
the second coefficient of an orthogonal polynomial: if the Riesz functional of `m` annihilates
`Xⁱ p` for all `i ≤ n` and `p` has degree at most `n + 1`, then Cramer's rule gives
`Δ_{n+1} · p.coeff n = -p.coeff (n + 1) · Δ'_{n+1}`.

## Main definitions

* `TauCeti.hankelDet' m n`: the determinant `Δ'_n`.

## Main results

* `TauCeti.hankelDet'_zero`, `TauCeti.hankelDet'_one`, `TauCeti.hankelDet'_two`: the cases `n ≤ 2`.
* `TauCeti.hankelDet'_succ`: `Δ'_{n+1}` as the determinant of a Hankel matrix with updated last
  column.
* `RingHom.map_hankelDet'`: the determinants `Δ'_n` commute with ring homomorphisms.
* `TauCeti.hankelDet_succ_mul_coeff`: the relation with the second coefficient of an orthogonal
  polynomial.

The determinant `Δ'_n` and the relation with the second coefficient follow B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, file `DLMF/OrthogonalPolynomials/GeneralIdentities.lean`
(`shiftedHankelDeterminant`, `monic_subleading_coeff_moment_determinant`).

## References

* *NIST Digital Library of Mathematical Functions*, §18.2, 18.2.28.
-/

public section

open Polynomial Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The determinant `Δ'_n` of the `n × n` Hankel matrix of `m` with its last column replaced by
`(m (i + n))_{i<n}` (DLMF 18.2.28); `Δ'₀ = 0`. -/
def hankelDet' (m : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 0 else
    (Matrix.of fun i j : Fin n => m (if (j : ℕ) + 1 = n then i + n else i + j)).det

/-- The defining formula of `TauCeti.hankelDet'`. -/
theorem hankelDet'_def (m : ℕ → R) (n : ℕ) :
    hankelDet' m n = if n = 0 then 0 else
      (Matrix.of fun i j : Fin n => m (if (j : ℕ) + 1 = n then i + n else i + j)).det :=
  (rfl)

/-- `Δ'₀ = 0`. -/
@[simp]
theorem hankelDet'_zero (m : ℕ → R) : hankelDet' m 0 = 0 := by
  simp [hankelDet'_def]

/-- `Δ'₁ = m₁`. -/
@[simp]
theorem hankelDet'_one (m : ℕ → R) : hankelDet' m 1 = m 1 := by
  simp [hankelDet'_def]

/-- `Δ'₂ = m₀ m₃ - m₂ m₁`. -/
theorem hankelDet'_two (m : ℕ → R) : hankelDet' m 2 = m 0 * m 3 - m 2 * m 1 := by
  simp [hankelDet'_def, det_fin_two]

/-- `Δ'_{n+1}` is the determinant of the Hankel matrix of size `n + 1` with its last column
replaced by `(m (i + n + 1))_i`. -/
theorem hankelDet'_succ (m : ℕ → R) (n : ℕ) :
    hankelDet' m (n + 1) =
      ((hankelMatrix m (n + 1)).updateCol (Fin.last n) fun i => m (i + (n + 1))).det := by
  rw [hankelDet'_def, ite_eq_right n.succ_ne_zero]
  congr 1
  ext i j
  rw [of_apply, updateCol_apply, hankelMatrix_apply]
  simp only [Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff, apply_ite m]

/-- The determinants `Δ'_n` commute with ring homomorphisms. -/
theorem _root_.RingHom.map_hankelDet' {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ → R) (n : ℕ) :
    f (hankelDet' m n) = hankelDet' (fun k => f (m k)) n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [hankelDet'_succ, hankelDet'_succ, f.map_det, RingHom.mapMatrix_apply, map_updateCol,
      hankelMatrix_map, Function.comp_def]

/-- **The second coefficient of an orthogonal polynomial.** If `p` has degree at most `n + 1` and
the Riesz functional of `m` vanishes on `Xⁱ p` for `i ≤ n`, then
`Δ_{n+1} · p.coeff n = -p.coeff (n + 1) · Δ'_{n+1}`. -/
theorem hankelDet_succ_mul_coeff {m : ℕ → R} {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n + 1)
    (h : ∀ i ≤ n, rieszFunctional m (X ^ i * p) = 0) :
    hankelDet m (n + 1) * p.coeff n = -p.coeff (n + 1) * hankelDet' m (n + 1) := by
  -- the orthogonality relations as a linear system for the coefficients of degree at most `n`
  have hsys : hankelMatrix m (n + 1) *ᵥ (fun j : Fin (n + 1) => p.coeff j) =
      -p.coeff (n + 1) • fun i : Fin (n + 1) => m (i + (n + 1)) := by
    funext i
    have hi := h i (Nat.lt_succ_iff.1 i.isLt)
    rw [p.as_sum_range' (n + 2) (by omega), Finset.mul_sum, map_sum, Finset.sum_range_succ] at hi
    simp only [X_pow_mul_monomial, rieszFunctional_monomial] at hi
    rw [mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, neg_mul, add_comm (i : ℕ),
      ← eq_neg_of_add_eq_zero_left hi,
      ← Fin.sum_univ_eq_sum_range (fun j : ℕ => p.coeff j * m (j + i)) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hankelMatrix_apply, mul_comm, add_comm (i : ℕ)]
  -- Cramer's rule
  have hcr := congrFun (congrArg (cramer (hankelMatrix m (n + 1))) hsys) (Fin.last n)
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, map_smul,
    Pi.smul_apply, Pi.smul_apply, cramer_apply, ← hankelDet'_succ, det_hankelMatrix] at hcr
  simpa using hcr

end TauCeti
