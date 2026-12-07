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

The companion matrix of size `n` has ones on the subdiagonal and the negatives of the
first `n` coefficients in its last column. For a monic skew polynomial of degree `n`
over a commutative ring, comparison with `Polynomial.companion` gives the determinant.
A unit constant coefficient then gives an invertible matrix.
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

/-- The size-`n` companion matrix of the first `n` coefficients of a skew polynomial. -/
def companion (p : SkewPolynomial R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then -p.coeff i else 0

/-- Entries of the skew companion matrix. -/
theorem companion_apply (p : SkewPolynomial R) (i j : Fin n) :
    p.companion n i j =
      if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then -p.coeff i else 0 :=
  (rfl)

/-- Before the last column, the companion matrix sends a coordinate vector to the next one. -/
@[simp] theorem companion_apply_castSucc (p : SkewPolynomial R) {n : ℕ}
    (i : Fin (n + 1)) (j : Fin n) :
    p.companion (n + 1) i j.castSucc = if j.succ = i then 1 else 0 := by
  have hj : (j : ℕ) + 1 ≠ n + 1 := by omega
  rw [companion_apply, Fin.val_castSucc, ite_eq_right hj]
  simp [Fin.ext_iff, Fin.val_succ, eq_comm]

/-- The last column is the negative of the first `n + 1` coefficients. -/
@[simp] theorem companion_apply_last (p : SkewPolynomial R) {n : ℕ}
    (i : Fin (n + 1)) : p.companion (n + 1) i (Fin.last n) = -p.coeff i := by
  have hi : (i : ℕ) ≠ n + 1 := by omega
  simp [companion_apply, hi]

end Ring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- For a monic skew polynomial of degree `n`, the size-`n` determinant is the constant
coefficient with the sign determined by the degree. -/
@[simp] theorem det_companion (p : SkewPolynomial R) (hn : p.coeff n = 1)
    (hgt : ∀ j > n, p.coeff j = 0) :
    (p.companion n).det = (-1) ^ n * p.coeff 0 := by
  nontriviality R
  have hcomp : p.companion n =
      Matrix.reindex (finCongr (companionPolynomial p hn hgt).natDegree)
        (finCongr (companionPolynomial p hn hgt).natDegree)
        (companionPolynomial p hn hgt).val.companion := by
    ext i j
    simp [companion_apply, coeff_companionPolynomial]
  rw [hcomp, Matrix.det_reindex_self, Polynomial.det_companion (companionPolynomial p hn hgt).monic,
    Polynomial.MonicDegreeEq.natDegree, coeff_companionPolynomial]

end CommRing

end SkewPolynomial
