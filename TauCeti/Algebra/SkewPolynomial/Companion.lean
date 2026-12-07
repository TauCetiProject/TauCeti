/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

/-!
# Companion matrices of skew polynomials

For a monic skew polynomial, the companion matrix has ones on the subdiagonal and the
negatives of the lower coefficients in its last column. The ordinary `Polynomial.companion`
supplies the underlying matrix and its determinant. A unit constant coefficient gives an
invertible matrix over a commutative ring.
-/

public noncomputable section

namespace SkewPolynomial

section Ring

variable {R : Type*} [Ring R] {n : ℕ}

-- Only the coefficients are used by the companion matrix.
private def companionPolynomial (p : SkewPolynomial R) (hn : p.coeff n = 1)
    (hgt : ∀ j > n, p.coeff j = 0) : Polynomial.MonicDegreeEq R n :=
  ⟨AddMonoidAlgebra.ofCoeff (Finsupp.domCongr Multiplicative.toAdd (SkewMonoidAlgebra.coeff p)),
    by simpa [SkewPolynomial.coeff, AddMonoidAlgebra.coeff_ofCoeff] using hn,
    fun j hj ↦ by simpa [SkewPolynomial.coeff, AddMonoidAlgebra.coeff_ofCoeff] using hgt j hj⟩

private theorem coeff_companionPolynomial (p : SkewPolynomial R) (hn : p.coeff n = 1)
    (hgt : ∀ j > n, p.coeff j = 0) (j : ℕ) :
    (companionPolynomial p hn hgt).val.coeff j = p.coeff j := by
  simp [companionPolynomial, SkewPolynomial.coeff, AddMonoidAlgebra.coeff_ofCoeff]

variable [Nontrivial R]

/-- The subdiagonal companion matrix of a monic skew polynomial of degree `n`. -/
def companion (p : SkewPolynomial R) (hn : p.coeff n = 1) (hgt : ∀ j > n, p.coeff j = 0) :
    Matrix (Fin n) (Fin n) R :=
  let q := companionPolynomial p hn hgt
  Matrix.reindex (finCongr q.natDegree) (finCongr q.natDegree) q.val.companion

/-- Entries of the skew companion matrix. -/
theorem companion_apply (p : SkewPolynomial R) (hn : p.coeff n = 1)
    (hgt : ∀ j > n, p.coeff j = 0) (i j : Fin n) :
    p.companion hn hgt i j =
      if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then -p.coeff i else 0 := by
  simp [companion, coeff_companionPolynomial]

/-- Before the last column, the companion matrix sends a coordinate vector to the next one. -/
@[simp] theorem companion_apply_castSucc (p : SkewPolynomial R) {n : ℕ}
    (hn : p.coeff (n + 1) = 1) (hgt : ∀ j > n + 1, p.coeff j = 0)
    (i : Fin (n + 1)) (j : Fin n) :
    p.companion hn hgt i j.castSucc = if j.succ = i then 1 else 0 := by
  have hj : (j : ℕ) + 1 ≠ n + 1 := by omega
  rw [companion_apply, Fin.val_castSucc, ite_eq_right hj]
  simp [Fin.ext_iff, Fin.val_succ, eq_comm]

/-- The last column is the negative of the coefficients below the leading term. -/
@[simp] theorem companion_apply_last (p : SkewPolynomial R) {n : ℕ}
    (hn : p.coeff (n + 1) = 1) (hgt : ∀ j > n + 1, p.coeff j = 0)
    (i : Fin (n + 1)) : p.companion hn hgt i (Fin.last n) = -p.coeff i := by
  have hi : (i : ℕ) ≠ n + 1 := by omega
  simp [companion_apply, hi]

end Ring

section CommRing

variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}

/-- Its determinant is the constant coefficient with the sign determined by the degree. -/
@[simp] theorem det_companion (p : SkewPolynomial R) (hn : p.coeff n = 1)
    (hgt : ∀ j > n, p.coeff j = 0) :
    (p.companion hn hgt).det = (-1) ^ n * p.coeff 0 := by
  rw [companion, Matrix.det_reindex_self,
    Polynomial.det_companion (companionPolynomial p hn hgt).monic,
    Polynomial.MonicDegreeEq.natDegree, coeff_companionPolynomial]

end CommRing

end SkewPolynomial
