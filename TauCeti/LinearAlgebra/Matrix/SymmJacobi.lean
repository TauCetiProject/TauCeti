/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import TauCeti.Algebra.BigOperators.Fin

/-!
# Symmetric Jacobi matrices

The finite symmetric Jacobi matrix, its entries and trace, Krylov matrix, and
first-coordinate properties of its eigenvectors over a domain.

## Main definitions and results

* `TauCeti.symmJacobi`: the symmetric tridiagonal matrix with prescribed diagonals.
* `TauCeti.jacobiKrylovMatrix`: the matrix of Krylov vectors of `symmJacobi`.
* `TauCeti.det_jacobiKrylovMatrix`: the product formula for the Krylov determinant.
* `TauCeti.trace_symmJacobi_sq`: the trace of the square in terms of the entries.
* `TauCeti.apply_zero_ne_zero_of_mulVec_symmJacobi_eq_smul`: a nonzero eigenvector has nonzero
  first coordinate when the subdiagonal is nonzero.

This module extracts and adapts the formalization from
[TauCetiProject/TauCeti#43456](https://github.com/TauCetiProject/TauCeti/pull/43456).

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
-/

public section

noncomputable section

open Matrix Finset Polynomial

namespace TauCeti

/-! ### Definition and entrywise properties -/

section Entries

variable {R : Type*} [Zero R] {n : ℕ}

/-- The symmetric tridiagonal `(n + 1) × (n + 1)` Jacobi matrix with diagonal entries `a` and
subdiagonal (and superdiagonal) entries `b`. -/
def symmJacobi (a : Fin (n + 1) → R) (b : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  let a' : ℕ → R := fun k => if h : k < n + 1 then a ⟨k, h⟩ else 0
  let b' : ℕ → R := fun k => if h : k < n then b ⟨k, h⟩ else 0
  jacobiMatrix b' a' (fun k => b' (k - 1)) (n + 1)

/-- The entries of the symmetric Jacobi matrix. -/
theorem symmJacobi_apply (a : Fin (n + 1) → R) (b : Fin n → R)
    (i j : Fin (n + 1)) :
    symmJacobi a b i j =
      if i = j then a i
      else if h : i.val + 1 = j.val then b ⟨i.val, by omega⟩
      else if h : j.val + 1 = i.val then b ⟨j.val, by omega⟩
      else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [symmJacobi, jacobiMatrix_apply, dite_eq_left i.isLt, ↓reduceIte]
  · have hji : (j : ℕ) ≠ i := fun h => hij (Fin.ext h.symm)
    simp only [symmJacobi, jacobiMatrix_apply, ite_eq_right hji, ite_eq_right hij]
    by_cases h₁ : i.val + 1 = j.val
    · have hi : i.val < n := by omega
      simp only [ite_eq_left h₁.symm, dite_eq_left hi, dite_eq_left h₁]
    · by_cases h₂ : j.val + 1 = i.val
      · have hj : j.val < n := by omega
        have hk : i.val - 1 = j.val := by omega
        simp only [ite_eq_right (Ne.symm h₁), ite_eq_left h₂.symm, dite_eq_right h₁,
          dite_eq_left h₂, hk, dite_eq_left hj]
      · simp only [ite_eq_right (Ne.symm h₁), ite_eq_right (Ne.symm h₂), dite_eq_right h₁,
          dite_eq_right h₂]

/-- The finite symmetric construction is a specialization of the sequence-indexed Jacobi matrix. -/
theorem symmJacobi_eq_jacobiMatrix {S : Type*} [Zero S] (a b : ℕ → S) :
    symmJacobi (fun i : Fin (n + 1) => a i) (fun i : Fin n => b i) =
      jacobiMatrix b a (fun k => b (k - 1)) (n + 1) := by
  unfold symmJacobi
  apply jacobiMatrix_congr
  · intro k hk
    simp [show k < n by omega]
  · intro k hk
    simp [hk]
  · intro k _ hk
    simp [show k - 1 < n by omega]

/-- The `(i, i)` diagonal entry of `symmJacobi a b` is `a i`. -/
@[simp]
theorem symmJacobi_apply_self (a : Fin (n + 1) → R) (b : Fin n → R) (i : Fin (n + 1)) :
    symmJacobi a b i i = a i := by
  simp only [symmJacobi, jacobiMatrix_apply_self, dite_eq_left i.isLt]

/-- The `(k, k + 1)` superdiagonal entry of `symmJacobi a b` is `b k`. -/
@[simp]
theorem symmJacobi_apply_castSucc_succ (a : Fin (n + 1) → R) (b : Fin n → R) (k : Fin n) :
    symmJacobi a b k.castSucc k.succ = b k := by
  rw [symmJacobi, jacobiMatrix_apply_superdiag _ _ _ (by simp)]
  simp only [Fin.val_castSucc, dite_eq_left k.isLt]

/-- The `(k + 1, k)` subdiagonal entry of `symmJacobi a b` is `b k`. -/
@[simp]
theorem symmJacobi_apply_succ_castSucc (a : Fin (n + 1) → R) (b : Fin n → R) (k : Fin n) :
    symmJacobi a b k.succ k.castSucc = b k := by
  rw [symmJacobi, jacobiMatrix_apply_subdiag _ _ _ (by simp)]
  simp only [Fin.val_succ, Nat.add_sub_cancel, dite_eq_left k.isLt]

/-- Entries strictly below the subdiagonal vanish. -/
@[simp]
theorem symmJacobi_apply_eq_zero_of_add_one_lt_left (a : Fin (n + 1) → R) (b : Fin n → R)
    {i j : Fin (n + 1)} (h : j.val + 1 < i.val) : symmJacobi a b i j = 0 := by
  exact jacobiMatrix_apply_eq_zero _ _ _ (Or.inr h)

/-- Entries strictly above the superdiagonal vanish. -/
@[simp]
theorem symmJacobi_apply_eq_zero_of_add_one_lt_right (a : Fin (n + 1) → R) (b : Fin n → R)
    {i j : Fin (n + 1)} (h : i.val + 1 < j.val) : symmJacobi a b i j = 0 := by
  exact jacobiMatrix_apply_eq_zero _ _ _ (Or.inl h)

/-- A Jacobi matrix is symmetric. -/
@[simp]
theorem symmJacobi_transpose (a : Fin (n + 1) → R) (b : Fin n → R) :
    (symmJacobi a b)ᵀ = symmJacobi a b := by
  apply Matrix.IsSymm.eq
  apply (isSymm_jacobiMatrix_iff _ _ _).mpr
  intro k _ _
  rfl

/-- Over a ring with trivial star (such as `ℝ`), every Jacobi matrix is Hermitian. -/
theorem isHermitian_symmJacobi [Star R] [TrivialStar R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    (symmJacobi a b).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, symmJacobi_transpose]

/-- Scaling the diagonal and subdiagonal vectors scales the Jacobi matrix. -/
theorem symmJacobi_smul {M : Type*} [SMulZeroClass M R] (c : M) (a : Fin (n + 1) → R)
    (b : Fin n → R) : symmJacobi (c • a) (c • b) = c • symmJacobi a b := by
  ext i j
  simp only [Matrix.smul_apply, symmJacobi_apply, Pi.smul_apply]
  split_ifs <;> simp_all

end Entries

/-! ### Trace identities -/

section Trace

variable {R : Type*} {n : ℕ}

/-- The trace of a Jacobi matrix is the sum of its diagonal entries. -/
@[simp]
theorem trace_symmJacobi [AddCommMonoid R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    (symmJacobi a b).trace = ∑ i, a i := by
  simp [Matrix.trace, Matrix.diag]

end Trace

/-! ### Krylov vectors and the Krylov matrix -/

section Krylov

variable {R : Type*} {n : ℕ}

/-- The `m`-th Krylov vector `(J ^ m) · 0` vanishes below row `m`. -/
theorem symmJacobi_pow_apply_eq_zero_of_lt [Semiring R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    ∀ (m : ℕ) {i : Fin (n + 1)}, m < i.val → (symmJacobi a b ^ m) i 0 = 0
  | 0, i, hi => by
      have hne : i ≠ 0 := fun h => by subst h; simp at hi
      simp [hne]
  | m + 1, i, hi => by
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjm : m < j.val
      · rw [symmJacobi_pow_apply_eq_zero_of_lt a b m hjm, mul_zero]
      · rw [symmJacobi_apply_eq_zero_of_add_one_lt_left a b (by omega), zero_mul]

/-- The entry `(i, 0)` of `J ^ i` is `∏_{j < i} b j`. -/
theorem symmJacobi_pow_val_apply_self_zero [CommSemiring R] (a : Fin (n + 1) → R)
    (b : Fin n → R)
    (i : Fin (n + 1)) :
    (symmJacobi a b ^ i.val) i 0 =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), b j := by
  induction i using Fin.induction with
  | zero => simp
  | succ k ih =>
      rw [Fin.val_succ, pow_succ', Matrix.mul_apply, Finset.sum_eq_single k.castSucc]
      · rw [symmJacobi_apply_succ_castSucc]
        have hcast : k.castSucc.val = k.val := Fin.val_castSucc k
        rw [← hcast, ih, hcast]
        have hfilt : Finset.univ.filter (fun j : Fin n => j.val < k.val + 1) =
            insert k (Finset.univ.filter (fun j : Fin n => j.val < k.val)) := by
          simpa only [Nat.lt_succ_iff, ← Fin.le_def, ← Fin.lt_def,
            Finset.filter_ge_eq_Iic, Finset.filter_gt_eq_Iio] using
            (Finset.insert_Iio k).symm
        have hk_not : k ∉ Finset.univ.filter (fun j : Fin n => j.val < k.val) := by simp
        rw [hfilt, Finset.prod_insert hk_not]
      · intro j _ hjk
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · rw [symmJacobi_apply_eq_zero_of_add_one_lt_left a b (by simp at hlt ⊢; omega), zero_mul]
        · rw [symmJacobi_pow_apply_eq_zero_of_lt a b k.val (by simpa using hgt), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- The Krylov matrix of `symmJacobi a b` with entry `(i, m)` equal to `(J ^ m) i 0`. -/
def jacobiKrylovMatrix [Semiring R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i m => (symmJacobi a b ^ m.val) i 0

/-- The `(i, m)` entry of `jacobiKrylovMatrix a b` is `(symmJacobi a b ^ m.val) i 0`. -/
@[simp]
theorem jacobiKrylovMatrix_apply [Semiring R] (a : Fin (n + 1) → R) (b : Fin n → R)
    (i m : Fin (n + 1)) :
    jacobiKrylovMatrix a b i m = (symmJacobi a b ^ m.val) i 0 := by
  simp [jacobiKrylovMatrix]

/-- The Krylov matrix is upper triangular. -/
theorem isUpperTriangular_jacobiKrylovMatrix [Semiring R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    (jacobiKrylovMatrix a b).IsUpperTriangular := fun _ _ h =>
  symmJacobi_pow_apply_eq_zero_of_lt a b _ h

/-- The determinant of the Krylov matrix is `∏ j : Fin n, b j ^ (n - j.val)`. -/
theorem det_jacobiKrylovMatrix [CommRing R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    (jacobiKrylovMatrix a b).det = ∏ j : Fin n, b j ^ (n - j.val) := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_jacobiKrylovMatrix a b)]
  simp only [jacobiKrylovMatrix, of_apply, symmJacobi_pow_val_apply_self_zero]
  simpa using Fin.prod_prefix_pow_succ b 1

/-- Entrywise expansion of `(J ^ (m + 1)) i j` using the tridiagonal structure of `J`. -/
theorem symmJacobi_pow_succ_apply [Semiring R] (a : Fin (n + 1) → R) (b : Fin n → R)
    (m : ℕ) (i j : Fin (n + 1)) :
    (symmJacobi a b ^ (m + 1)) i j =
      a i * (symmJacobi a b ^ m) i j +
      (if h : i.val < n then
        b ⟨i.val, h⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ j else 0) +
      (if h : 0 < i.val then
        b ⟨i.val - 1, by omega⟩ * (symmJacobi a b ^ m) ⟨i.val - 1, by omega⟩ j else 0) := by
  rw [pow_succ', Matrix.mul_apply]
  have hterm : ∀ r : Fin (n + 1), symmJacobi a b i r * (symmJacobi a b ^ m) r j =
      (if r = i then a i * (symmJacobi a b ^ m) i j else 0) +
      (if h : i.val < n then
        if r = ⟨i.val + 1, by omega⟩ then
          b ⟨i.val, h⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ j else 0 else 0) +
      (if h : 0 < i.val then
        if r = ⟨i.val - 1, by omega⟩ then
          b ⟨i.val - 1, by omega⟩ *
            (symmJacobi a b ^ m) ⟨i.val - 1, by omega⟩ j else 0 else 0) := by
    intro r
    rw [symmJacobi_apply]
    split_ifs <;>
      simp only [Fin.ext_iff] at * <;>
      first
      | omega
      | (simp only [add_zero]; exact congrArg (a i * ·)
          (congrArg (fun r => (symmJacobi a b ^ m) r j) (Fin.ext (by omega))))
      | (simp only [zero_add, add_zero]; exact congrArg₂ (· * ·)
          (congrArg b (Fin.ext (by omega)))
          (congrArg (fun r => (symmJacobi a b ^ m) r j) (Fin.ext (by omega))))
      | simp
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp
    · by_cases h : i.val < n
      · rw [dite_eq_left h]; simp_rw [dite_eq_left h]; simp
      · rw [dite_eq_right h]; simp_rw [dite_eq_right h]; simp
  · by_cases h : 0 < i.val
    · rw [dite_eq_left h]; simp_rw [dite_eq_left h]; simp
    · rw [dite_eq_right h]; simp_rw [dite_eq_right h]; simp

end Krylov

section TraceSquare

variable {R : Type*} {n : ℕ}

/-- The trace of the square of a Jacobi matrix is `∑ i, a i ^ 2 + 2 * ∑ k, b k ^ 2`. -/
theorem trace_symmJacobi_sq [CommSemiring R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    ((symmJacobi a b) ^ 2).trace = ∑ i, a i ^ 2 + 2 * ∑ k, b k ^ 2 := by
  have hentry (i : Fin (n + 1)) :
      (symmJacobi a b ^ 2) i i =
        a i ^ 2 + (if h : i.val < n then b ⟨i.val, h⟩ ^ 2 else 0) +
          (if h : 0 < i.val then b ⟨i.val - 1, by omega⟩ ^ 2 else 0) := by
    have hup (h : i.val < n) :
        symmJacobi a b ⟨i.val + 1, by omega⟩ i = b ⟨i.val, h⟩ := by
      simpa using symmJacobi_apply_succ_castSucc a b (⟨i.val, h⟩ : Fin n)
    have hdown (h : 0 < i.val) :
        symmJacobi a b ⟨i.val - 1, by omega⟩ i = b ⟨i.val - 1, by omega⟩ := by
      convert symmJacobi_apply_castSucc_succ a b (⟨i.val - 1, by omega⟩ : Fin n) using 1
      congr 1
      apply Fin.ext
      simp
      omega
    rw [show 2 = 1 + 1 by rfl, symmJacobi_pow_succ_apply, pow_one, symmJacobi_apply_self]
    by_cases h₁ : i.val < n <;> by_cases h₂ : 0 < i.val
    all_goals simp only [h₁, h₂, ↓reduceDIte, hup, hdown, Nat.reduceAdd, pow_two]
  simp_rw [Matrix.trace, Matrix.diag, hentry, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (n + 1), (if h : i.val < n then b ⟨i.val, h⟩ ^ 2 else 0) =
      ∑ k : Fin n, b k ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp
  have h2 : ∑ i : Fin (n + 1), (if h : 0 < i.val then b ⟨i.val - 1, by omega⟩ ^ 2 else 0) =
      ∑ k : Fin n, b k ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp
  rw [h1, h2]
  ring

end TraceSquare

section Eigenvectors

variable {n : ℕ}

/-- A finite symmetric Jacobi matrix is a sequence-indexed Jacobi matrix with the same
nonzero subdiagonal. -/
theorem exists_symmJacobi_eq_jacobiMatrix {K : Type*} [Zero K]
    {a : Fin (n + 1) → K} {b : Fin n → K} (hb : ∀ k, b k ≠ 0) :
    ∃ a' b' : ℕ → K, (∀ k < n, b' k ≠ 0) ∧
      symmJacobi a b = jacobiMatrix b' a' (fun k ↦ b' (k - 1)) (n + 1) := by
  let a' : ℕ → K := fun k ↦ if h : k < n + 1 then a ⟨k, h⟩ else 0
  let b' : ℕ → K := fun k ↦ if h : k < n then b ⟨k, h⟩ else 0
  exact ⟨a', b', (fun k hk ↦ by simpa [b', hk] using hb ⟨k, hk⟩), rfl⟩

/-- Any eigenvector of a Jacobi matrix with nonzero subdiagonal entries whose first coordinate
vanishes is the zero vector. -/
theorem eq_zero_of_mulVec_symmJacobi_eq_smul_of_apply_zero {K : Type*} [CommRing K] [IsDomain K]
    {a : Fin (n + 1) → K} {b : Fin n → K} (hb : ∀ k, b k ≠ 0) {μ : K}
    {v : Fin (n + 1) → K} (hv : symmJacobi a b *ᵥ v = μ • v) (h0 : v 0 = 0) :
    v = 0 := by
  obtain ⟨a', b', hb', hmatrix⟩ := exists_symmJacobi_eq_jacobiMatrix hb
  refine eq_zero_of_jacobiMatrix_mulVec_eq_zero b' (fun k ↦ a' k - μ)
    (fun k ↦ b' (k - 1)) hb' ?_ h0
  rw [← jacobiMatrix_sub_smul_one, Matrix.sub_mulVec, ← hmatrix, hv,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

/-- Every nonzero eigenvector of a Jacobi matrix with nonzero subdiagonal entries has nonzero
first coordinate. -/
theorem apply_zero_ne_zero_of_mulVec_symmJacobi_eq_smul {K : Type*} [CommRing K] [IsDomain K]
    {a : Fin (n + 1) → K} {b : Fin n → K} (hb : ∀ k, b k ≠ 0) {μ : K}
    {v : Fin (n + 1) → K} (hv : symmJacobi a b *ᵥ v = μ • v) (hne : v ≠ 0) :
    v 0 ≠ 0 :=
  fun h0 => hne (eq_zero_of_mulVec_symmJacobi_eq_smul_of_apply_zero hb hv h0)

end Eigenvectors

end TauCeti
