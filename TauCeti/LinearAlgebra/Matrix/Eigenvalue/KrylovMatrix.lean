/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import TauCeti.LinearAlgebra.Matrix.Krylov

/-!
# Krylov matrices of a Hessenberg reduction

The Krylov matrix `Matrix.krylovMatrix A x` of a square matrix `A` of order `n` and a vector `x`
has the columns `x, A x, …, A ^ (n - 1) x`. Its columns span the Krylov space
`Matrix.krylov A x n`.

If `H` is upper Hessenberg, the Krylov matrix of `H` at the first standard basis vector `e₀` is
upper triangular, and its `j`-th diagonal entry is the product `h₁₀ h₂₁ ⋯ h_(j, j-1)` of the
first `j` subdiagonal entries of `H`. Hence a reduction `H = Qᴴ A Q` of `A` to upper Hessenberg
form, with `Q` unitary with first column `q₀`, gives the factorization
`K(A, q₀) = Q K(H, e₀)` of the Krylov matrix of `A` at `q₀` into a unitary and an upper triangular
factor. Nothing is claimed about the signs or the vanishing of the diagonal entries.

## Main definitions

* `Matrix.krylovMatrix A x`: the matrix with columns `x, A x, …, A ^ (n - 1) x`.

## Main results

* `Matrix.span_range_col_krylovMatrix`: the columns of the Krylov matrix span the Krylov space.
* `Matrix.mul_krylovMatrix`: if `P A = B P`, then `P K(A, x) = K(B, P x)`.
* `Matrix.IsUpperHessenberg.pow_apply_eq_zero`, `Matrix.IsUpperHessenberg.pow_apply_zero`: the
  entries of `H ^ k` below the `k`-th subdiagonal vanish, and the entry `(k, 0)` is the product of
  the first `k` subdiagonal entries of `H`.
* `Matrix.IsUpperHessenberg.isUpperTriangular_krylovMatrix`,
  `Matrix.IsUpperHessenberg.krylovMatrix_apply_self`: `K(H, e₀)` is upper triangular, with the
  diagonal described above.
* `Matrix.conjTranspose_mul_krylovMatrix`, `Matrix.krylovMatrix_eq_mul_krylovMatrix`: the Krylov
  form `Qᴴ K(A, q₀) = K(Qᴴ A Q, e₀)` of a unitary reduction to Hessenberg form.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, (33.6)–(33.7), p. 253.
-/

public section

namespace Matrix

variable {R : Type*} {n : ℕ}

section Krylov

/-- The Krylov matrix `[x, A x, …, A ^ (n - 1) x]` of a square matrix `A` of order `n` and a
vector `x`. -/
def krylovMatrix [Semiring R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i (j : Fin n) ↦ (A ^ (j : ℕ) *ᵥ x) i

/-- The defining formula of `Matrix.krylovMatrix`. -/
theorem krylovMatrix_def [Semiring R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    krylovMatrix A x = Matrix.of fun i (j : Fin n) ↦ (A ^ (j : ℕ) *ᵥ x) i :=
  (rfl)

/-- The entry `(i, j)` of the Krylov matrix is the `i`-th coordinate of `A ^ j x`. -/
@[simp]
theorem krylovMatrix_apply [Semiring R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R)
    (i j : Fin n) : krylovMatrix A x i j = (A ^ (j : ℕ) *ᵥ x) i :=
  (rfl)

/-- The `j`-th column of the Krylov matrix is `A ^ j x`. -/
@[simp]
theorem col_krylovMatrix [Semiring R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (j : Fin n) :
    (krylovMatrix A x).col j = A ^ (j : ℕ) *ᵥ x :=
  funext fun i ↦ krylovMatrix_apply A x i j

/-- The columns of the Krylov matrix of order `n` span the Krylov space `K_n(A, x)`. -/
theorem span_range_col_krylovMatrix [CommRing R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    Submodule.span R (Set.range (krylovMatrix A x).col) = krylov A x n := by
  rw [krylov_def, funext (col_krylovMatrix A x)]

/-- If `P` intertwines `A` and `B`, that is `P A = B P`, then it maps the Krylov matrix of `A` at
`x` to that of `B` at `P x`. -/
theorem mul_krylovMatrix [Semiring R] {A B P : Matrix (Fin n) (Fin n) R} (h : P * A = B * P)
    (x : Fin n → R) : P * krylovMatrix A x = krylovMatrix B (P *ᵥ x) := by
  ext i j
  have hpow : P * A ^ (j : ℕ) = B ^ (j : ℕ) * P := SemiconjBy.pow_right h j
  rw [krylovMatrix_apply, mulVec_mulVec, ← hpow, ← mulVec_mulVec]
  simp only [Matrix.mul_apply, krylovMatrix_apply, mulVec, dotProduct]

end Krylov

section Hessenberg

/-- The entries of the `k`-th power of an upper Hessenberg matrix below the `k`-th subdiagonal
vanish. -/
theorem IsUpperHessenberg.pow_apply_eq_zero [Semiring R] {H : Matrix (Fin n) (Fin n) R}
    (hH : H.IsUpperHessenberg) {k : ℕ} {i j : Fin n} (h : (j : ℕ) + k < i) :
    (H ^ k) i j = 0 := by
  induction k generalizing i with
  | zero => rw [pow_zero, one_apply_ne (Fin.ne_of_gt h)]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases lt_or_ge ((j : ℕ) + k) a with ha | ha
    · rw [ih ha, mul_zero]
    · rw [isUpperHessenberg_fin_iff.1 hH i a (by omega), zero_mul]

/-- For an upper Hessenberg matrix `H`, the entry `(j, 0)` of `H ^ j` is the product
`h₁₀ h₂₁ ⋯ h_(j, j-1)` of the first `j` subdiagonal entries. -/
theorem IsUpperHessenberg.pow_apply_zero [CommSemiring R]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hH : H.IsUpperHessenberg) (j : Fin (n + 1)) :
    (H ^ (j : ℕ)) j 0 = ∏ i : Fin (n + 1) with i.val < j.val, H (i + 1) i := by
  induction j using Fin.induction with
  | zero => simp
  | succ k ih =>
    have hfilter : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < k.succ.val) =
        insert k.castSucc (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < k.castSucc.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hfilter, Finset.prod_insert (by simp), ← ih, Fin.coeSucc_eq_succ, Fin.val_succ,
      Fin.val_castSucc, pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun a _ ha ↦ ?_
    -- only the index `a = k` contributes: `H` vanishes for `a < k`, and `H ^ k` for `a > k`
    rcases lt_or_gt_of_ne (fun h ↦ ha (Fin.ext h) : a.val ≠ k.castSucc.val) with h | h
    · rw [isUpperHessenberg_fin_iff.1 hH _ a (by simpa using h), zero_mul]
    · rw [hH.pow_apply_eq_zero (by simpa using h), mul_zero]

/-- The Krylov matrix of an upper Hessenberg matrix at the first standard basis vector is upper
triangular. -/
theorem IsUpperHessenberg.isUpperTriangular_krylovMatrix [Semiring R]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hH : H.IsUpperHessenberg) :
    (krylovMatrix H (Pi.single 0 1)).IsUpperTriangular := fun i j hij ↦ by
  rw [krylovMatrix_apply, mulVec_single_one, col_apply,
    hH.pow_apply_eq_zero (by simpa using hij)]

/-- The `j`-th diagonal entry of the Krylov matrix of an upper Hessenberg matrix at the first
standard basis vector is the product `h₁₀ h₂₁ ⋯ h_(j, j-1)` of the first `j` subdiagonal
entries. -/
theorem IsUpperHessenberg.krylovMatrix_apply_self [CommSemiring R]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hH : H.IsUpperHessenberg) (j : Fin (n + 1)) :
    krylovMatrix H (Pi.single 0 1) j j =
      ∏ i : Fin (n + 1) with i.val < j.val, H (i + 1) i := by
  rw [krylovMatrix_apply, mulVec_single_one, col_apply, hH.pow_apply_zero]

end Hessenberg

section Unitary

variable {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R}

/-- A unitary similarity with matrix `Q` transforms the Krylov matrix at the first column `q₀` of
`Q` into the one at the first standard basis vector: `K(A, q₀) = Q K(Qᴴ A Q, e₀)`. -/
theorem krylovMatrix_eq_mul_krylovMatrix [Semiring R] [StarRing R]
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) :
    krylovMatrix A (fun i ↦ Q i 0) = Q * krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1) := by
  have h : Q * (Qᴴ * A * Q) = A * Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hQ, Matrix.one_mul]
  rw [mul_krylovMatrix h, mulVec_single_one]
  congr 1

/-- **Krylov form of a reduction to Hessenberg form.** If `H = Qᴴ A Q` is upper Hessenberg for a
unitary `Q` with first column `q₀`, then `Qᴴ K(A, q₀) = K(H, e₀)`, which is upper triangular with
`j`-th diagonal entry `h₁₀ h₂₁ ⋯ h_(j, j-1)`. -/
theorem conjTranspose_mul_krylovMatrix [CommSemiring R] [StarRing R]
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) R))
    (hH : (Qᴴ * A * Q).IsUpperHessenberg) :
    Qᴴ * krylovMatrix A (fun i ↦ Q i 0) = krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1) ∧
      (krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1)).IsUpperTriangular ∧
      ∀ j, krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1) j j =
        ∏ i : Fin (n + 1) with i.val < j.val, (Qᴴ * A * Q) (i + 1) i := by
  refine ⟨?_, hH.isUpperTriangular_krylovMatrix, hH.krylovMatrix_apply_self⟩
  rw [krylovMatrix_eq_mul_krylovMatrix hQ, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem hQ, Matrix.one_mul]

end Unitary

end Matrix
