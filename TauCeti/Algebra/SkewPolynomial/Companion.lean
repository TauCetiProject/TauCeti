/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
import Mathlib.Algebra.Polynomial.OfFn
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

/-!
# Companion matrices of skew polynomials

The companion matrix of size `n` has ones on the subdiagonal and the negatives of the
first `n` coefficients in its last column (`Matrix.companion`). Over a commutative ring,
comparison with `Polynomial.companion` gives the determinant in positive size. A unit constant
coefficient then gives an invertible matrix.
-/

public noncomputable section

namespace SkewPolynomial

section Ring

variable {R : Type*} [Ring R] {n : ℕ}

/-- The size-`n` companion matrix of the first `n` coefficients of a skew polynomial. -/
def companion (p : SkewPolynomial R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.companion fun i ↦ -p.coeff i

/-- The size-`n` companion matrix of `p` is the companion matrix whose last column consists of the
negatives of the first `n` coefficients of `p`. -/
theorem companion_def (p : SkewPolynomial R) (n : ℕ) :
    p.companion n = Matrix.companion fun i ↦ -p.coeff i :=
  (rfl)

/-- The last column of the companion matrix of `X ^ (n + 1) - c` is `(c, 0, …, 0)`. -/
theorem neg_coeff_monomial_succ_sub_C (c : R) (i : Fin (n + 1)) :
    -(monomial (n + 1) 1 - C c : SkewPolynomial R).coeff i =
      (Pi.single 0 c : Fin (n + 1) → R) i := by
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp [coeff_monomial, i.isLt.ne]

/-- Entries of the skew companion matrix. -/
theorem companion_apply (p : SkewPolynomial R) (i j : Fin n) :
    p.companion n i j =
      if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then -p.coeff i else 0 :=
  Matrix.companion_apply _ i j

/-- Before the last column, the companion matrix sends a coordinate vector to the next one. -/
@[simp] theorem companion_apply_castSucc (p : SkewPolynomial R) {n : ℕ}
    (i : Fin (n + 1)) (j : Fin n) :
    p.companion (n + 1) i j.castSucc = if j.succ = i then 1 else 0 :=
  Matrix.companion_apply_castSucc _ i j

/-- The last column is the negative of the first `n + 1` coefficients. -/
@[simp] theorem companion_apply_last (p : SkewPolynomial R) {n : ℕ}
    (i : Fin (n + 1)) : p.companion (n + 1) i (Fin.last n) = -p.coeff i :=
  Matrix.companion_apply_last _ i

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- In positive size, the determinant of the skew companion matrix is the constant
coefficient with the sign determined by the size. -/
@[simp] theorem det_companion_succ (p : SkewPolynomial R) (n : ℕ) :
    (p.companion (n + 1)).det = (-1) ^ (n + 1) * p.coeff 0 := by
  nontriviality R
  classical
  -- The monic comparison polynomial has the same coefficients below the matrix size.
  let q : Polynomial.MonicDegreeEq R (n + 1) := by
    refine ⟨Polynomial.ofFn (n + 1) (fun i ↦ p.coeff i) + Polynomial.monomial (n + 1) 1,
      by simp, fun j hj ↦ ?_⟩
    simp [hj.le, hj.ne.symm]
  have hcoeff (j : ℕ) (hj : j < n + 1) : q.val.coeff j = p.coeff j := by
    simp [q, hj, hj.ne]
  have hcomp : p.companion (n + 1) =
      Matrix.reindex (finCongr q.natDegree) (finCongr q.natDegree) q.val.companion := by
    ext i j
    simp [companion_apply, hcoeff _ i.isLt]
  rw [hcomp, Matrix.det_reindex_self, Polynomial.det_companion q.monic, q.natDegree,
    hcoeff 0 (Nat.zero_lt_succ n)]

end CommRing

end SkewPolynomial
