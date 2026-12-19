/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.Analysis.Matrix.SpectralMeasure.Vector
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence

/-!
# Symmetric tridiagonal Jacobi matrices and their spectral data

A symmetric tridiagonal matrix of size `(n + 1) × (n + 1)` is determined by its diagonal entries
`a : Fin (n + 1) → R` and its subdiagonal entries `b : Fin n → R`. When `R = ℝ` and every
subdiagonal entry is nonzero, `TauCeti.symmJacobi a b` is a classical Jacobi matrix: all `n + 1`
eigenvalues are simple, so the decreasingly ordered spectrum `TauCeti.jacobiEigenvalues a b` is
strictly antitone, and every eigenvector has nonzero first coordinate.

For the sequence-indexed, not necessarily symmetric tridiagonal construction, see
`TauCeti.jacobiMatrix` in `TauCeti.RingTheory.Polynomial.ThreeTermRecurrence`.

The spectral weights `q k = (v k 0) ^ 2` — the squared first coordinates of unit eigenvectors for
the ordered eigenvalues `λ k` — are independent of eigenvector sign choices and sum to `1`. We
define `TauCeti.jacobiSpectralWeight` directly by the Lagrange interpolation formula in the
matrix and its ordered eigenvalues, which makes it canonically defined, globally measurable, and
continuous on the open locus of nonvanishing subdiagonals, while agreeing with `(v k 0) ^ 2`
there.

## Main definitions

* `TauCeti.symmJacobi`: the symmetric tridiagonal matrix with diagonal `a` and subdiagonal `b`.
* `TauCeti.jacobiKrylovMatrix`: the `(n + 1) × (n + 1)` matrix with columns `(J ^ m) · 0`.
* `TauCeti.jacobiEigenvalues`: the decreasingly ordered eigenvalues of a real Jacobi matrix,
  indexed directly by `Fin (n + 1)`.
* `TauCeti.jacobiSpectralWeight`: the canonical spectral weights of a real Jacobi matrix.

## Main results

* `TauCeti.trace_symmJacobi_sq`:
  `((symmJacobi a b) ^ 2).trace = ∑ i, a i ^ 2 + 2 * ∑ k, b k ^ 2`.
* `TauCeti.symmJacobi_apply`, `TauCeti.jacobiEigenvalues_apply`,
  `TauCeti.charpoly_symmJacobi`, and `TauCeti.exists_mulVec_eq_smul_jacobiEigenvalues`:
  entrywise and spectral descriptions of the Jacobi matrix.
* `TauCeti.det_jacobiKrylovMatrix`: the Krylov matrix is upper triangular with determinant
  `∏ j : Fin n, b j ^ (n - j.val)`.
* `TauCeti.strictAnti_jacobiEigenvalues`: a real Jacobi matrix with nonzero subdiagonal entries
  has strictly decreasing eigenvalues.
* `TauCeti.jacobiSpectralWeight_eq_sq_eigenvector`: on the nonvanishing-subdiagonal locus, the
  Lagrange spectral weight equals `(v 0) ^ 2` for any unit eigenvector `v` of that eigenvalue.
* `TauCeti.symmJacobi_pow_apply_zero_zero`: moment identity
  `((symmJacobi a b) ^ r) 0 0 = ∑ k, jacobiSpectralWeight a b k * jacobiEigenvalues a b k ^ r`.
* `TauCeti.prod_pow_eq_prod_sqrt_jacobiSpectralWeight_mul_vandermonde`: the Dumitriu–Edelman
  Vandermonde–weight identity linking `∏ j, b j ^ (n - j)` to the spectral weights and the
  Vandermonde product of the eigenvalues.

This module extracts and adapts the formalization from
[TauCetiProject/TauCeti#43456](https://github.com/TauCetiProject/TauCeti/pull/43456).

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §4.5.1.
-/

public section

noncomputable section

open Matrix Finset Polynomial
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Definition and entrywise properties -/

section Entries

variable {R : Type*} [Zero R] {n : ℕ}

/-- The symmetric tridiagonal `(n + 1) × (n + 1)` Jacobi matrix with diagonal entries `a` and
subdiagonal (and superdiagonal) entries `b`. -/
def symmJacobi (a : Fin (n + 1) → R) (b : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    if i = j then a i
    else if h : j.val = i.val + 1 then b ⟨i.val, by omega⟩
    else if h' : i.val = j.val + 1 then b ⟨j.val, by omega⟩
    else 0

/-- The entries of the symmetric Jacobi matrix. -/
theorem symmJacobi_apply (a : Fin (n + 1) → R) (b : Fin n → R)
    (i j : Fin (n + 1)) :
    symmJacobi a b i j =
      if i = j then a i
      else if h : i.val + 1 = j.val then b ⟨i.val, by omega⟩
      else if h : j.val + 1 = i.val then b ⟨j.val, by omega⟩
      else 0 := by
  simp only [symmJacobi, Matrix.of_apply, eq_comm]

/-- The finite symmetric construction is a specialization of the sequence-indexed Jacobi matrix. -/
theorem symmJacobi_eq_jacobiMatrix {S : Type*} [Zero S] (a b : ℕ → S) :
    symmJacobi (fun i : Fin (n + 1) => a i) (fun i : Fin n => b i) =
      jacobiMatrix b a (fun k => b (k - 1)) (n + 1) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [symmJacobi, jacobiMatrix_apply]
  · have hji : (j : ℕ) ≠ i := fun h => hij (Fin.ext h.symm)
    simp only [symmJacobi, jacobiMatrix_apply, Matrix.of_apply,
      ite_eq_right hij, ite_eq_right hji]
    split_ifs <;> try rfl
    congr 1
    omega

/-- The `(i, i)` diagonal entry of `symmJacobi a b` is `a i`. -/
@[simp]
theorem symmJacobi_apply_self (a : Fin (n + 1) → R) (b : Fin n → R) (i : Fin (n + 1)) :
    symmJacobi a b i i = a i := by
  simp [symmJacobi]

/-- The `(k, k + 1)` superdiagonal entry of `symmJacobi a b` is `b k`. -/
@[simp]
theorem symmJacobi_apply_castSucc_succ (a : Fin (n + 1) → R) (b : Fin n → R) (k : Fin n) :
    symmJacobi a b k.castSucc k.succ = b k := by
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt (Fin.castSucc_lt_succ (i := k))
  simp [symmJacobi, hne]

/-- The `(k + 1, k)` subdiagonal entry of `symmJacobi a b` is `b k`. -/
@[simp]
theorem symmJacobi_apply_succ_castSucc (a : Fin (n + 1) → R) (b : Fin n → R) (k : Fin n) :
    symmJacobi a b k.succ k.castSucc = b k := by
  have hne : k.succ ≠ k.castSucc := (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := k))).symm
  have h1 : ¬(k.castSucc.val = k.succ.val + 1) := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have h2 : k.succ.val = k.castSucc.val + 1 := by simp
  rw [symmJacobi, of_apply, ite_eq_right hne, dite_eq_right h1, dite_eq_left h2]
  rfl

/-- Entries strictly below the subdiagonal vanish. -/
@[simp]
theorem symmJacobi_apply_of_add_one_lt_left (a : Fin (n + 1) → R) (b : Fin n → R)
    {i j : Fin (n + 1)} (h : j.val + 1 < i.val) : symmJacobi a b i j = 0 := by
  have h1 : i ≠ j := fun hij => by subst hij; omega
  have h2 : ¬(j.val = i.val + 1) := by omega
  have h3 : ¬(i.val = j.val + 1) := by omega
  rw [symmJacobi, of_apply, ite_eq_right h1, dite_eq_right h2, dite_eq_right h3]

/-- Entries strictly above the superdiagonal vanish. -/
@[simp]
theorem symmJacobi_apply_of_add_one_lt_right (a : Fin (n + 1) → R) (b : Fin n → R)
    {i j : Fin (n + 1)} (h : i.val + 1 < j.val) : symmJacobi a b i j = 0 := by
  have h1 : i ≠ j := fun hij => by subst hij; omega
  have h2 : ¬(j.val = i.val + 1) := by omega
  have h3 : ¬(i.val = j.val + 1) := by omega
  rw [symmJacobi, of_apply, ite_eq_right h1, dite_eq_right h2, dite_eq_right h3]

/-- A Jacobi matrix is symmetric. -/
@[simp]
theorem symmJacobi_transpose (a : Fin (n + 1) → R) (b : Fin n → R) :
    (symmJacobi a b)ᵀ = symmJacobi a b := by
  ext i j
  simp only [transpose_apply, symmJacobi, of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right hji, ite_eq_right hij]
    by_cases h1 : i.val = j.val + 1
    · have h2 : ¬(j.val = i.val + 1) := by omega
      rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1]
    · by_cases h2 : j.val = i.val + 1
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left h2]
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2, dite_eq_right h1]

/-- Over a ring with trivial star (such as `ℝ`), every Jacobi matrix is Hermitian. -/
theorem isHermitian_symmJacobi [Star R] [TrivialStar R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    (symmJacobi a b).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, symmJacobi_transpose]

/-- Scaling the diagonal and subdiagonal vectors scales the Jacobi matrix. -/
theorem symmJacobi_smul {M : Type*} [SMulZeroClass M R] (c : M) (a : Fin (n + 1) → R)
    (b : Fin n → R) : symmJacobi (c • a) (c • b) = c • symmJacobi a b := by
  ext i j
  simp only [Matrix.smul_apply, symmJacobi, of_apply]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right hij, ite_eq_right hij]
    by_cases h1 : j.val = i.val + 1
    · simp [h1]
    · by_cases h2 : i.val = j.val + 1
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2, Pi.smul_apply]
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2, smul_zero]

/-- The Jacobi matrix depends continuously on its diagonal and subdiagonal entries. -/
@[fun_prop]
theorem continuous_symmJacobi [TopologicalSpace R] :
    Continuous fun p : (Fin (n + 1) → R) × (Fin n → R) => symmJacobi p.1 p.2 := by
  refine continuous_matrix fun i j => ?_
  simp only [symmJacobi, of_apply]
  split_ifs
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const

/-- The Jacobi matrix depends measurably on its diagonal and subdiagonal entries. -/
@[fun_prop]
theorem measurable_symmJacobi [MeasurableSpace R] :
    Measurable fun p : (Fin (n + 1) → R) × (Fin n → R) => symmJacobi p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  simp only [symmJacobi, of_apply]
  split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact measurable_const

end Entries

/-! ### Trace identities -/

section Trace

variable {R : Type*} {n : ℕ}

/-- The trace of a Jacobi matrix is the sum of its diagonal entries. -/
@[simp]
theorem trace_symmJacobi [AddCommMonoid R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    (symmJacobi a b).trace = ∑ i, a i := by
  simp [Matrix.trace, Matrix.diag]

/-- Entrywise decomposition of the squared entries in column `i` of `symmJacobi a b`. -/
private theorem symmJacobi_col_sq_eq [CommSemiring R] (a : Fin (n + 1) → R) (b : Fin n → R)
    (i j : Fin (n + 1)) :
    symmJacobi a b j i ^ 2 =
      (if j = i then a i ^ 2 else 0) +
      (if h : i.val < n then if j = ⟨i.val + 1, by omega⟩ then b ⟨i.val, h⟩ ^ 2 else 0 else 0) +
      (if h : 0 < i.val then
        if j = ⟨i.val - 1, by omega⟩ then b ⟨i.val - 1, by omega⟩ ^ 2 else 0 else 0) := by
  simp only [symmJacobi, of_apply]
  split_ifs <;>
    simp only [Fin.ext_iff] at * <;>
    first
    | omega
    | (simp only [add_zero]; congr 2; ext; omega)
    | (simp only [zero_add]; congr 2; ext; omega)
    | simp

/-- The sum of squared entries in column `i` of `symmJacobi a b`. -/
private theorem sum_sq_symmJacobi_col [CommSemiring R] (a : Fin (n + 1) → R) (b : Fin n → R)
    (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), symmJacobi a b j i ^ 2 =
      a i ^ 2 + (if h : i.val < n then b ⟨i.val, h⟩ ^ 2 else 0) +
        (if h : 0 < i.val then b ⟨i.val - 1, by omega⟩ ^ 2 else 0) := by
  simp_rw [symmJacobi_col_sq_eq, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp
    · split_ifs <;> simp
  · split_ifs <;> simp

/-- The trace of the square of a Jacobi matrix is `∑ i, a i ^ 2 + 2 * ∑ k, b k ^ 2`. -/
theorem trace_symmJacobi_sq [CommSemiring R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    ((symmJacobi a b) ^ 2).trace = ∑ i, a i ^ 2 + 2 * ∑ k, b k ^ 2 := by
  rw [sq]
  nth_rewrite 1 [← symmJacobi_transpose a b]
  rw [Matrix.trace_transpose_mul_eq_sum]
  rw [Finset.sum_comm]
  simp_rw [← pow_two, sum_sq_symmJacobi_col, Finset.sum_add_distrib]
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

end Trace

/-! ### Krylov vectors and the Krylov matrix -/

section Krylov

variable {R : Type*} {n : ℕ}

/-- The `m`-th Krylov vector `(J ^ m) · 0` vanishes below row `m`. -/
theorem symmJacobi_pow_apply_zero_of_lt [Semiring R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    ∀ (m : ℕ) {i : Fin (n + 1)}, m < i.val → (symmJacobi a b ^ m) i 0 = 0
  | 0, i, hi => by
      have hne : i ≠ 0 := fun h => by subst h; simp at hi
      simp [hne]
  | m + 1, i, hi => by
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjm : m < j.val
      · rw [symmJacobi_pow_apply_zero_of_lt a b m hjm, mul_zero]
      · rw [symmJacobi_apply_of_add_one_lt_left a b (by omega), zero_mul]

/-- The leading entry `(J ^ i) i 0` of the `i`-th Krylov vector is `∏_{j < i} b j`. -/
theorem symmJacobi_pow_apply_zero_self [CommSemiring R] (a : Fin (n + 1) → R) (b : Fin n → R)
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
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hk_not : k ∉ Finset.univ.filter (fun j : Fin n => j.val < k.val) := by simp
        rw [hfilt, Finset.prod_insert hk_not]
      · intro j _ hjk
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · rw [symmJacobi_apply_of_add_one_lt_left a b (by simp at hlt ⊢; omega), zero_mul]
        · rw [symmJacobi_pow_apply_zero_of_lt a b k.val (by simpa using hgt), mul_zero]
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
  symmJacobi_pow_apply_zero_of_lt a b _ h

/-- The determinant of the Krylov matrix is `∏ j : Fin n, b j ^ (n - j.val)`. -/
theorem det_jacobiKrylovMatrix [CommRing R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    (jacobiKrylovMatrix a b).det = ∏ j : Fin n, b j ^ (n - j.val) := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_jacobiKrylovMatrix a b)]
  simp only [jacobiKrylovMatrix, of_apply, symmJacobi_pow_apply_zero_self]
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

/-! ### Simplicity of eigenvalues and spectral weights -/

section Spectral

variable {n : ℕ}

private theorem exists_symmJacobi_eq_jacobiMatrix {K : Type*} [CommRing K]
    {a : Fin (n + 1) → K} {b : Fin n → K} (hb : ∀ k, b k ≠ 0) :
    ∃ a' b' : ℕ → K, (∀ k < n, b' k ≠ 0) ∧
      symmJacobi a b = jacobiMatrix b' a' (fun k ↦ b' (k - 1)) (n + 1) := by
  let a' : ℕ → K := fun k ↦ if h : k < n + 1 then a ⟨k, h⟩ else 0
  let b' : ℕ → K := fun k ↦ if h : k < n then b ⟨k, h⟩ else 0
  have ha' : (fun i : Fin (n + 1) ↦ a' i) = a := by
    funext i
    simp only [a', dite_eq_left i.isLt]
  have hb' : (fun i : Fin n ↦ b' i) = b := by
    funext i
    simp only [b', dite_eq_left i.isLt]
  refine ⟨a', b', (fun k hk ↦ by simpa [b', hk] using hb ⟨k, hk⟩), ?_⟩
  simpa only [ha', hb'] using symmJacobi_eq_jacobiMatrix (n := n) a' b'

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

/-- The decreasingly ordered eigenvalues of `symmJacobi a b`, indexed directly by `Fin (n + 1)`.
-/
def jacobiEigenvalues (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun k => (isHermitian_symmJacobi a b).eigenvalues₀ (k.cast (Fintype.card_fin (n + 1)).symm)

/-- The Jacobi eigenvalues are the ordered Hermitian eigenvalues reindexed by `Fin (n + 1)`. -/
theorem jacobiEigenvalues_apply (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (k : Fin (n + 1)) :
    jacobiEigenvalues a b k =
      (isHermitian_symmJacobi a b).eigenvalues₀ (k.cast (Fintype.card_fin (n + 1)).symm) := by
  simp only [jacobiEigenvalues]

/-- The characteristic polynomial factors over the ordered Jacobi eigenvalues. -/
theorem charpoly_symmJacobi (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    (symmJacobi a b).charpoly =
      ∏ k, (Polynomial.X - Polynomial.C (jacobiEigenvalues a b k)) := by
  rw [(isHermitian_symmJacobi a b).charpoly_eq_prod_eigenvalues₀]
  simpa only [jacobiEigenvalues, finCongr_apply, RCLike.ofReal_real_eq_id, id_eq] using
    ((finCongr (Fintype.card_fin (n + 1)).symm).prod_comp
      (fun k => Polynomial.X - Polynomial.C ((isHermitian_symmJacobi a b).eigenvalues₀ k))).symm

/-- The ordered eigenvalues of `symmJacobi a b` are antitone. -/
theorem antitone_jacobiEigenvalues (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    Antitone (jacobiEigenvalues a b) := fun _ _ hij =>
  (isHermitian_symmJacobi a b).eigenvalues₀_antitone (Fin.le_def.mpr hij)

/-- The ordered eigenvalues of `symmJacobi a b` depend continuously on `(a, b)`. -/
@[fun_prop]
theorem continuous_jacobiEigenvalues :
    Continuous fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => jacobiEigenvalues p.1 p.2 := by
  refine continuous_pi fun k => (continuous_apply _).comp ?_
  exact Matrix.continuous_eigenvalues₀.comp
    (continuous_symmJacobi.subtype_mk fun p => isHermitian_symmJacobi p.1 p.2)

/-- The ordered eigenvalues of `symmJacobi a b` depend measurably on `(a, b)`. -/
@[fun_prop]
theorem measurable_jacobiEigenvalues :
    Measurable fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => jacobiEigenvalues p.1 p.2 :=
  continuous_jacobiEigenvalues.measurable

/-- The orthonormal basis of eigenvectors of `symmJacobi a b` aligned with `jacobiEigenvalues`. -/
private def jacobiEigenvectorBasis (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  ((isHermitian_symmJacobi a b).eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm).reindex
      (finCongr (Fintype.card_fin (n + 1)))

private theorem mulVec_jacobiEigenvectorBasis (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (k : Fin (n + 1)) :
    symmJacobi a b *ᵥ ⇑(jacobiEigenvectorBasis a b k) =
      jacobiEigenvalues a b k • ⇑(jacobiEigenvectorBasis a b k) := by
  have h := (isHermitian_symmJacobi a b).mulVec_eigenvectorBasis_reindex_eq_eigenvalues₀_smul
      (k.cast (Fintype.card_fin (n + 1)).symm)
  simpa only [jacobiEigenvectorBasis, OrthonormalBasis.reindex_apply, finCongr_symm,
    finCongr_apply, jacobiEigenvalues, RCLike.ofReal_real_eq_id, id_eq] using h

/-- Each ordered Jacobi eigenvalue has a unit eigenvector. -/
theorem exists_mulVec_eq_smul_jacobiEigenvalues (a : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (k : Fin (n + 1)) :
    ∃ v : EuclideanSpace ℝ (Fin (n + 1)), ‖v‖ = 1 ∧
      symmJacobi a b *ᵥ ⇑v = jacobiEigenvalues a b k • ⇑v :=
  ⟨jacobiEigenvectorBasis a b k, (jacobiEigenvectorBasis a b).orthonormal.1 k,
    mulVec_jacobiEigenvectorBasis a b k⟩

/-- A real Jacobi matrix with nonzero subdiagonal entries has strictly decreasing eigenvalues. -/
theorem strictAnti_jacobiEigenvalues {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ} (hb : ∀ k, b k ≠ 0) :
    StrictAnti (jacobiEigenvalues a b) := by
  obtain ⟨a', b', hb', hmatrix⟩ := exists_symmJacobi_eq_jacobiMatrix hb
  have hstrict (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (hM : M = jacobiMatrix b' a' (fun k ↦ b' (k - 1)) (n + 1))
      (hHerm : M.IsHermitian) : StrictAnti hHerm.eigenvalues₀ := by
    subst M
    exact hHerm.eigenvalues₀_strictAnti_of_jacobiMatrix hb'
  intro i j hij
  exact hstrict _ hmatrix (isHermitian_symmJacobi a b)
    (by simpa using hij)

/-- If the characteristic polynomial of `symmJacobi a b` splits over `ℝ` with decreasing roots
`lam`, then `jacobiEigenvalues a b = lam`. -/
theorem jacobiEigenvalues_eq_of_charpoly_eq {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    {lam : Fin (n + 1) → ℝ} (hlam : Antitone lam)
    (hchar : (symmJacobi a b).charpoly =
      ∏ k, (Polynomial.X - Polynomial.C (lam k))) :
    jacobiEigenvalues a b = lam := by
  let μ : Fin (Fintype.card (Fin (n + 1))) → ℝ :=
    fun k => lam (k.cast (Fintype.card_fin (n + 1)))
  have hμ : Antitone μ := by
    intro i j hij
    exact hlam (by simpa [μ] using hij)
  have hprod : ∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C (lam k)) =
      ∏ k : Fin (Fintype.card (Fin (n + 1))),
        (Polynomial.X - Polynomial.C (μ k)) := by
    refine Fintype.prod_equiv (finCongr (Fintype.card_fin (n + 1))).symm _ _ fun k => ?_
    simp [μ]
  have hchar' : (symmJacobi a b).charpoly =
      ∏ k, (Polynomial.X - Polynomial.C (μ k)) := by
    rw [← hprod]
    exact hchar
  have heig := (isHermitian_symmJacobi a b).eigenvalues₀_eq_of_charpoly_eq hμ hchar'
  funext k
  simpa [jacobiEigenvalues, μ] using
    congrFun heig (k.cast (Fintype.card_fin (n + 1)).symm)

/-- Scaling a Jacobi matrix by a nonnegative scalar `s` scales its ordered eigenvalues by `s`. -/
theorem jacobiEigenvalues_smul {s : ℝ} (hs : 0 ≤ s) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    jacobiEigenvalues (s • a) (s • b) = s • jacobiEigenvalues a b := by
  have hchar : (symmJacobi (s • a) (s • b)).charpoly =
      ∏ k, (Polynomial.X - Polynomial.C (s * jacobiEigenvalues a b k)) := by
    rw [symmJacobi_smul]
    exact Matrix.charpoly_smul_eq_prod_X_sub_C (charpoly_symmJacobi a b) s
  ext k
  simpa [Pi.smul_apply, smul_eq_mul] using
    congrFun (jacobiEigenvalues_eq_of_charpoly_eq
      (fun _ _ hij => mul_le_mul_of_nonneg_left (antitone_jacobiEigenvalues a b hij) hs) hchar) k

/-- The sum of squares of the eigenvalues equals the trace of the square of the Jacobi matrix. -/
theorem sum_jacobiEigenvalues_sq (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    ∑ k : Fin (n + 1), jacobiEigenvalues a b k ^ 2 = ∑ i, a i ^ 2 + 2 * ∑ k, b k ^ 2 := by
  calc
    _ = ∑ k, (isHermitian_symmJacobi a b).eigenvalues₀ k ^ 2 := by
      apply Fintype.sum_equiv (finCongr (Fintype.card_fin (n + 1))).symm
      intro k
      simp [jacobiEigenvalues]
    _ = (symmJacobi a b ^ 2).trace := by
      simpa using (isHermitian_symmJacobi a b).sum_eigenvalues₀_pow_eq_re_trace_pow 2
    _ = _ := trace_symmJacobi_sq a b

/-- For any polynomial `p` and real Jacobi matrix `J`, `(aeval J p) 0 0` is the weighted sum of
`p (λ k)` against the squared first entries of the orthonormal eigenvector basis. -/
private theorem aeval_symmJacobi_zero_zero (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (p : ℝ[X]) :
    (Polynomial.aeval (symmJacobi a b) p) 0 0 =
      ∑ k : Fin (n + 1), (jacobiEigenvectorBasis a b k 0) ^ 2 *
        p.eval (jacobiEigenvalues a b k) := by
  let hJ := isHermitian_symmJacobi a b
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1))))).symm.trans
      (finCongr (Fintype.card_fin (n + 1)))
  calc
    _ = ∫ x, p.eval x ∂hJ.vectorSpectralMeasure (Pi.single 0 1) := by
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using
        (hJ.integral_eval_vectorSpectralMeasure (Pi.single 0 1) p).symm
    _ = ∑ i, ‖hJ.eigenvectorBasis.repr (WithLp.toLp 2 (Pi.single 0 1)) i‖ ^ 2 *
        p.eval (hJ.eigenvalues i) := by
      simpa only [smul_eq_mul] using hJ.integral_vectorSpectralMeasure (Pi.single 0 1) p.eval
    _ = _ := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      simp [e, jacobiEigenvectorBasis, jacobiEigenvalues, Matrix.IsHermitian.eigenvalues,
        OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_single_right, Real.norm_eq_abs]

/-- The canonical spectral weight associated to the `k`-th decreasing eigenvalue of
`symmJacobi a b`, defined by the Lagrange interpolation ratio in the matrix and its ordered
eigenvalues. On the nonvanishing-subdiagonal locus it equals `(v k 0) ^ 2` for every unit
eigenvector `v k` of the `k`-th eigenvalue. -/
def jacobiSpectralWeight (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  (Polynomial.aeval (symmJacobi a b)
    (Lagrange.basis Finset.univ (jacobiEigenvalues a b) k)) 0 0

private theorem list_prod_sub_smul_eq_aeval (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (k : Fin (n + 1)) :
    (((List.finRange (n + 1)).filter (· ≠ k)).map
      fun j => symmJacobi a b - jacobiEigenvalues a b j •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).prod =
      Polynomial.aeval (symmJacobi a b)
        (∏ j ∈ Finset.univ.erase k,
          (Polynomial.X - Polynomial.C (jacobiEigenvalues a b j))) := by
  have hcomp : (fun j => symmJacobi a b - jacobiEigenvalues a b j •
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      (Polynomial.aeval (symmJacobi a b)) ∘
        (fun j => Polynomial.X - Polynomial.C (jacobiEigenvalues a b j)) := by
    funext j
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hcomp, ← List.map_map, ← map_list_prod]
  congr 1
  have hnd : ((List.finRange (n + 1)).filter (· ≠ k)).Nodup :=
    (List.nodup_finRange (n + 1)).filter _
  have hfin : (((List.finRange (n + 1)).filter (· ≠ k)).toFinset) = Finset.univ.erase k := by
    ext j
    simp [Finset.mem_erase]
  rw [← hfin, List.prod_toFinset _ hnd]

/-- The spectral weight is the Lagrange interpolation ratio, including at repeated eigenvalues. -/
theorem jacobiSpectralWeight_eq_aeval_div (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (k : Fin (n + 1)) :
    jacobiSpectralWeight a b k =
      (Polynomial.aeval (symmJacobi a b)
        (∏ j ∈ Finset.univ.erase k,
          (Polynomial.X - Polynomial.C (jacobiEigenvalues a b j)))) 0 0 /
        ∏ j ∈ Finset.univ.erase k, (jacobiEigenvalues a b k - jacobiEigenvalues a b j) := by
  let lam := jacobiEigenvalues a b
  let s := Finset.univ.erase k
  have hk : k ∈ Finset.univ := Finset.mem_univ k
  have hweight : Lagrange.nodalWeight Finset.univ lam k =
      (∏ j ∈ s, (lam k - lam j))⁻¹ := by
    rw [Lagrange.nodalWeight, Finset.prod_inv_distrib]
  have hbasis : Lagrange.basis Finset.univ lam k =
      Polynomial.C ((∏ j ∈ s, (lam k - lam j))⁻¹) *
        ∏ j ∈ s, (Polynomial.X - Polynomial.C (lam j)) := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hk, hweight,
      ← Lagrange.nodal_erase_eq_nodal_div hk, Lagrange.nodal_eq]
  rw [jacobiSpectralWeight, hbasis]
  simp [lam, s, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, div_eq_mul_inv, mul_comm]

/-- The spectral weight as its unconditional matrix-product ratio. -/
private theorem jacobiSpectralWeight_apply (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (k : Fin (n + 1)) :
    jacobiSpectralWeight a b k =
      ((((List.finRange (n + 1)).filter (· ≠ k)).map
          fun j => symmJacobi a b - jacobiEigenvalues a b j •
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).prod) 0 0 /
        ∏ j ∈ Finset.univ.erase k, (jacobiEigenvalues a b k - jacobiEigenvalues a b j) := by
  rw [jacobiSpectralWeight_eq_aeval_div, ← list_prod_sub_smul_eq_aeval]

private theorem jacobiSpectralWeight_eq_sq_basis {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (hb : ∀ j, b j ≠ 0) (k : Fin (n + 1)) :
    jacobiSpectralWeight a b k = (jacobiEigenvectorBasis a b k 0) ^ 2 := by
  let lam := jacobiEigenvalues a b
  have hstrict : StrictAnti lam := strictAnti_jacobiEigenvalues hb
  have hInjective : Set.InjOn lam (↑(Finset.univ : Finset (Fin (n + 1)))) :=
    fun i _ j _ hij => hstrict.injective hij
  rw [jacobiSpectralWeight, aeval_symmJacobi_zero_zero, Finset.sum_eq_single k]
  · change (jacobiEigenvectorBasis a b k).ofLp 0 ^ 2 *
      (Lagrange.basis Finset.univ lam k).eval (lam k) =
        (jacobiEigenvectorBasis a b k).ofLp 0 ^ 2
    -- `EuclideanSpace` is a `WithLp` wrapper; `.ofLp 0` exposes the coordinate used here.
    rw [Lagrange.eval_basis_self hInjective (Finset.mem_univ k)]
    simp
  · intro m _ hmk
    change (jacobiEigenvectorBasis a b m).ofLp 0 ^ 2 *
      (Lagrange.basis Finset.univ lam k).eval (lam m) = 0
    -- As above, the `.ofLp` coercion exposes the underlying function coordinate.
    rw [Lagrange.eval_basis_of_ne hmk.symm (Finset.mem_univ m)]
    simp
  · intro h
    exact (h (Finset.mem_univ k)).elim

/-- On the nonvanishing-subdiagonal locus, `jacobiSpectralWeight a b k` equals `(v 0) ^ 2` for
every unit eigenvector `v` of `symmJacobi a b` with eigenvalue `jacobiEigenvalues a b k`. -/
theorem jacobiSpectralWeight_eq_sq_eigenvector {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (hb : ∀ j, b j ≠ 0) (k : Fin (n + 1)) {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv_norm : ‖v‖ = 1)
    (hv_eig : symmJacobi a b *ᵥ ⇑v = jacobiEigenvalues a b k • ⇑v) :
    jacobiSpectralWeight a b k = (v 0) ^ 2 := by
  rw [jacobiSpectralWeight_eq_sq_basis hb k]
  let u := jacobiEigenvectorBasis a b k
  have hu_norm : ‖u‖ = 1 := (jacobiEigenvectorBasis a b).orthonormal.1 k
  have hu : symmJacobi a b *ᵥ ⇑u = jacobiEigenvalues a b k • ⇑u :=
    mulVec_jacobiEigenvectorBasis a b k
  have hlin : v 0 • ⇑u = u 0 • ⇑v := by
    obtain ⟨a', b', hb', hmatrix⟩ := exists_symmJacobi_eq_jacobiMatrix hb
    let E := Module.End.eigenspace (symmJacobi a b).mulVecLin (jacobiEigenvalues a b k)
    have hdim' (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (hM : M = jacobiMatrix b' a' (fun i ↦ b' (i - 1)) (n + 1)) :
        Module.finrank ℝ (Module.End.eigenspace M.mulVecLin (jacobiEigenvalues a b k)) ≤ 1 := by
      subst M
      exact finrank_eigenspace_jacobiMatrix_le_one b' a' (fun i ↦ b' (i - 1)) hb' _
    have hdim : Module.finrank ℝ E ≤ 1 := hdim' _ hmatrix
    obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hdim
    let u' : E := ⟨⇑u, Module.End.mem_eigenspace_iff.mpr hu⟩
    let v' : E := ⟨⇑v, Module.End.mem_eigenspace_iff.mpr hv_eig⟩
    obtain ⟨c, hc⟩ := hw u'
    obtain ⟨d, hd⟩ := hw v'
    have hu' : c • (w : Fin (n + 1) → ℝ) = ⇑u := congrArg Subtype.val hc
    have hv' : d • (w : Fin (n + 1) → ℝ) = ⇑v := congrArg Subtype.val hd
    rw [← hu', ← hv']
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hE : v 0 • u = u 0 • v := by
    ext r
    have hr := congrFun hlin r
    simpa [PiLp.smul_apply, smul_eq_mul] using hr
  have hnorm := congrArg (fun x => ‖x‖ ^ 2) hE
  simp only [norm_smul, Real.norm_eq_abs, sq_abs, hv_norm, hu_norm, mul_one] at hnorm
  exact hnorm.symm

/-- Every spectral weight of a Jacobi matrix with nonzero subdiagonals is strictly positive. -/
theorem jacobiSpectralWeight_pos {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ} (hb : ∀ j, b j ≠ 0)
    (k : Fin (n + 1)) : 0 < jacobiSpectralWeight a b k := by
  rw [jacobiSpectralWeight_eq_sq_basis hb k]
  have hne : jacobiEigenvectorBasis a b k 0 ≠ 0 :=
    apply_zero_ne_zero_of_mulVec_symmJacobi_eq_smul hb (mulVec_jacobiEigenvectorBasis a b k)
      (fun h => (jacobiEigenvectorBasis a b).orthonormal.ne_zero k (PiLp.ext (congrFun h)))
  exact sq_pos_of_ne_zero hne

/-- The spectral weights of a Jacobi matrix with nonzero subdiagonals sum to `1`. -/
theorem sum_jacobiSpectralWeight {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ} (hb : ∀ j, b j ≠ 0) :
    ∑ k : Fin (n + 1), jacobiSpectralWeight a b k = 1 := by
  simp_rw [jacobiSpectralWeight_eq_sq_basis hb]
  let e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hparseval := (jacobiEigenvectorBasis a b).sum_sq_inner_right e0
  have he0 : ‖e0‖ ^ 2 = 1 := by simp [e0]
  rw [he0] at hparseval
  convert hparseval using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : ⟪jacobiEigenvectorBasis a b k, e0⟫ = jacobiEigenvectorBasis a b k 0 := by
    simp [e0, EuclideanSpace.inner_single_right]
  rw [hinner]

/-- Moment identity: `((symmJacobi a b) ^ r) 0 0` is the `r`-th moment of the discrete
spectral measure `∑ k, q k δ_{λ k}`. -/
theorem symmJacobi_pow_apply_zero_zero {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ} (hb : ∀ j, b j ≠ 0)
    (r : ℕ) :
    (symmJacobi a b ^ r) 0 0 =
      ∑ k : Fin (n + 1), jacobiSpectralWeight a b k * jacobiEigenvalues a b k ^ r := by
  simp_rw [jacobiSpectralWeight_eq_sq_basis hb]
  simpa using aeval_symmJacobi_zero_zero a b (Polynomial.X ^ r)

private theorem lagrangeBasisDivisor_smul {s x y : ℝ} (hs : s ≠ 0) :
    Lagrange.basisDivisor (s * x) (s * y) =
      (Lagrange.basisDivisor x y).comp (Polynomial.C s⁻¹ * Polynomial.X) := by
  rw [Lagrange.basisDivisor, Lagrange.basisDivisor, Polynomial.mul_comp,
    Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [show s * x - s * y = s * (x - y) by ring]
  have hcoeff : (s * (x - y))⁻¹ = (x - y)⁻¹ * s⁻¹ := by
    rw [mul_inv]
    ring
  rw [hcoeff]
  have hinside : Polynomial.C s⁻¹ * Polynomial.X - Polynomial.C y =
      Polynomial.C s⁻¹ * (Polynomial.X - Polynomial.C (s * y)) := by
    calc
      Polynomial.C s⁻¹ * Polynomial.X - Polynomial.C y =
          Polynomial.C s⁻¹ * Polynomial.X - Polynomial.C s⁻¹ * Polynomial.C (s * y) := by
            congr 1
            calc
              Polynomial.C y = Polynomial.C (s⁻¹ * (s * y)) := by
                congr 1
                rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
              _ = Polynomial.C s⁻¹ * Polynomial.C (s * y) := by rw [Polynomial.C_mul]
      _ = Polynomial.C s⁻¹ * (Polynomial.X - Polynomial.C (s * y)) := by rw [mul_sub]
  rw [Polynomial.C_comp]
  calc
    Polynomial.C ((x - y)⁻¹ * s⁻¹) * (Polynomial.X - Polynomial.C (s * y)) =
        Polynomial.C (x - y)⁻¹ *
          (Polynomial.C s⁻¹ * Polynomial.X - Polynomial.C y) := by
            rw [hinside, ← mul_assoc, Polynomial.C_mul]

private theorem lagrangeBasis_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ} (hs : s ≠ 0) (lam : ι → ℝ) (k : ι) :
    Lagrange.basis Finset.univ (s • lam) k =
      (Lagrange.basis Finset.univ lam k).comp (Polynomial.C s⁻¹ * Polynomial.X) := by
  change (∏ j ∈ Finset.univ.erase k, Lagrange.basisDivisor (s * lam k) (s * lam j)) =
    (∏ j ∈ Finset.univ.erase k, Lagrange.basisDivisor (lam k) (lam j)).comp
      (Polynomial.C s⁻¹ * Polynomial.X)
  rw [Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun j _ => lagrangeBasisDivisor_smul hs

/-- Positive scaling of a Jacobi matrix leaves its spectral weights unchanged. -/
theorem jacobiSpectralWeight_smul {s : ℝ} (hs : 0 < s) {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ} :
    jacobiSpectralWeight (s • a) (s • b) = jacobiSpectralWeight a b := by
  have hscale (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
      Polynomial.aeval (s • M) (Polynomial.C s⁻¹ * Polynomial.X) = M := by
    simp [Algebra.algebraMap_eq_smul_one, hs.ne']
  ext k
  rw [jacobiSpectralWeight, jacobiSpectralWeight]
  rw [symmJacobi_smul, jacobiEigenvalues_smul hs.le]
  rw [lagrangeBasis_smul hs.ne' (jacobiEigenvalues a b) k]
  rw [Polynomial.aeval_comp, hscale]

private theorem continuous_jacobiSpectralWeight_num (k : Fin (n + 1)) :
    Continuous fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) =>
      ((((List.finRange (n + 1)).filter (· ≠ k)).map
        fun j => symmJacobi p.1 p.2 -
          jacobiEigenvalues p.1 p.2 j •
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).prod) 0 0 := by
  have hlam : ∀ j, Continuous fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) =>
      jacobiEigenvalues p.1 p.2 j := fun j =>
    (continuous_apply j).comp continuous_jacobiEigenvalues
  exact ((continuous_apply 0).comp ((continuous_apply 0).comp
    (continuous_list_prod _ fun j _ =>
      continuous_symmJacobi.sub ((hlam j).smul continuous_const))))

private theorem continuous_jacobiSpectralWeight_den (k : Fin (n + 1)) :
    Continuous fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) =>
      ∏ j ∈ Finset.univ.erase k,
        (jacobiEigenvalues p.1 p.2 k - jacobiEigenvalues p.1 p.2 j) := by
  fun_prop

/-- The spectral weight vector is globally measurable. -/
@[fun_prop]
theorem measurable_jacobiSpectralWeight :
    Measurable fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => jacobiSpectralWeight p.1 p.2 := by
  refine measurable_pi_iff.mpr fun k => ?_
  simp_rw [jacobiSpectralWeight_apply]
  exact (continuous_jacobiSpectralWeight_num k).measurable.div
    (continuous_jacobiSpectralWeight_den k).measurable

/-- The spectral weight vector is continuous on the locus of nonvanishing subdiagonals. -/
theorem continuousOn_jacobiSpectralWeight :
    ContinuousOn (fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => jacobiSpectralWeight p.1 p.2)
      {p | ∀ j, p.2 j ≠ 0} := by
  refine continuousOn_pi.mpr fun k => ?_
  simp_rw [jacobiSpectralWeight_apply]
  exact (continuous_jacobiSpectralWeight_num k).continuousOn.div
    (continuous_jacobiSpectralWeight_den k).continuousOn fun p hp =>
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr ((strictAnti_jacobiEigenvalues hp).injective.ne
          (Finset.ne_of_mem_erase hj).symm)

/-! ### The Dumitriu–Edelman Vandermonde–weight identity -/

private theorem eigenvectorMatrix_transpose_mul_krylov (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    (Matrix.of fun i k => jacobiEigenvectorBasis a b k i)ᵀ * jacobiKrylovMatrix a b =
      Matrix.diagonal (fun k => jacobiEigenvectorBasis a b k 0) *
        Matrix.vandermonde (jacobiEigenvalues a b) := by
  let lam := jacobiEigenvalues a b
  let v := jacobiEigenvectorBasis a b
  ext k m
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hJm : ∀ r : ℕ, ∑ i, v k i * (symmJacobi a b ^ r) i 0 = lam k ^ r * v k 0 := by
    intro r
    have hp := congrFun
      (Matrix.pow_mulVec_eq_pow_smul (mulVec_jacobiEigenvectorBasis a b k) r) 0
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hp
    calc
      ∑ i, v k i * (symmJacobi a b ^ r) i 0 =
          ∑ i, (symmJacobi a b ^ r) 0 i * v k i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : (symmJacobi a b ^ r) i 0 = (symmJacobi a b ^ r) 0 i := by
          have htrans : (symmJacobi a b ^ r)ᵀ = symmJacobi a b ^ r := by
            rw [transpose_pow, symmJacobi_transpose]
          simpa only [transpose_apply] using congrFun (congrFun htrans 0) i
        rw [hsym, mul_comm]
      _ = lam k ^ r * v k 0 := hp
  simpa [jacobiKrylovMatrix, mul_comm] using hJm m.val

/-- **Vandermonde–weight identity**: for a Jacobi matrix with strictly positive subdiagonal
entries, `∏ j, b j ^ (n - j)` equals the product of the square roots of its spectral weights
times the Vandermonde product of its ordered eigenvalues. -/
theorem prod_pow_eq_prod_sqrt_jacobiSpectralWeight_mul_vandermonde {a : Fin (n + 1) → ℝ}
    {b : Fin n → ℝ} (hb : ∀ j, 0 < b j) :
    ∏ j : Fin n, b j ^ (n - j.val) =
      (∏ k : Fin (n + 1), Real.sqrt (jacobiSpectralWeight a b k)) *
        ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
          (jacobiEigenvalues a b i - jacobiEigenvalues a b j) := by
  have hbne : ∀ j, b j ≠ 0 := fun j => (hb j).ne'
  let v := jacobiEigenvectorBasis a b
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i k => v k i
  have hdetU : |Uᵀ.det| = 1 := by
    have h := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).det_to_matrix_orthonormalBasis v
    rw [Module.Basis.det_apply, Real.norm_eq_abs] at h
    rw [Matrix.det_transpose]
    exact h
  have hdet : |(Uᵀ * jacobiKrylovMatrix a b).det| =
      |(Matrix.diagonal (fun k => v k 0) * Matrix.vandermonde (jacobiEigenvalues a b)).det| :=
    congrArg (fun M : Matrix _ _ ℝ => |M.det|) (eigenvectorMatrix_transpose_mul_krylov a b)
  simp only [Matrix.det_mul, abs_mul, hdetU, one_mul, Matrix.det_diagonal,
    Matrix.det_vandermonde, det_jacobiKrylovMatrix] at hdet
  rw [abs_of_pos (Finset.prod_pos fun j _ => pow_pos (hb j) _)] at hdet
  rw [hdet]
  congr 1
  · rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [jacobiSpectralWeight_eq_sq_basis hbne k, Real.sqrt_sq_eq_abs]
  · rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hlt := strictAnti_jacobiEigenvalues (a := a) hbne (Finset.mem_Ioi.mp hj)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]

end Spectral

end TauCeti
