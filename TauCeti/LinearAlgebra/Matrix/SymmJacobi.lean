/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.KrylovMatrix
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import TauCeti.Algebra.BigOperators.Fin.PrefixProducts

/-!
# Symmetric Jacobi matrices

The finite symmetric Jacobi matrix, its entries and trace, Krylov matrix, and
first-coordinate properties of its eigenvectors over a domain.

## Main definitions and results

* `TauCeti.symmJacobi`: the symmetric tridiagonal matrix with prescribed diagonals.
* `TauCeti.det_krylovMatrix_symmJacobi`: the product formula for the Krylov determinant.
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

/-- A finite symmetric Jacobi matrix uses the zero-padded coefficient sequences. -/
theorem symmJacobi_eq_jacobiMatrix (a : Fin (n + 1) → R) (b : Fin n → R) :
    symmJacobi a b =
      jacobiMatrix (fun k => if h : k < n then b ⟨k, h⟩ else 0)
        (fun k => if h : k < n + 1 then a ⟨k, h⟩ else 0)
        (fun k => if h : k - 1 < n then b ⟨k - 1, h⟩ else 0) (n + 1) := by
  unfold symmJacobi
  rfl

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

/-- A symmetric Jacobi matrix is upper Hessenberg. -/
theorem isUpperHessenberg_symmJacobi (a : Fin (n + 1) → R) (b : Fin n → R) :
    (symmJacobi a b).IsUpperHessenberg :=
  isUpperHessenberg_fin_iff.2 fun _ _ h => symmJacobi_apply_eq_zero_of_add_one_lt_left a b h

/-- Entries strictly above the superdiagonal vanish. -/
@[simp]
theorem symmJacobi_apply_eq_zero_of_add_one_lt_right (a : Fin (n + 1) → R) (b : Fin n → R)
    {i j : Fin (n + 1)} (h : i.val + 1 < j.val) : symmJacobi a b i j = 0 := by
  exact jacobiMatrix_apply_eq_zero _ _ _ (Or.inl h)

/-- A symmetric tridiagonal matrix is determined by its diagonal and subdiagonal. -/
theorem _root_.Matrix.eq_symmJacobi_of_isSymm_of_isTridiagonal
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hsymm : M.IsSymm)
    (htri : M.IsTridiagonal) :
    M = symmJacobi (fun i => M i i) (fun k => M k.succ k.castSucc) := by
  have hzero := Matrix.isTridiagonal_fin_iff.mp htri
  symm
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · by_cases h1 : j.val = i.val + 1
    · let k : Fin n := ⟨i.val, by omega⟩
      have hi : i = k.castSucc := Fin.ext rfl
      have hj : j = k.succ := Fin.ext (by simp [k, h1])
      rw [hi, hj, symmJacobi_apply_castSucc_succ]
      have heq := congrFun (congrFun hsymm.eq k.succ) k.castSucc
      exact heq.symm
    · by_cases h2 : i.val = j.val + 1
      · let k : Fin n := ⟨j.val, by omega⟩
        have hj : j = k.castSucc := Fin.ext rfl
        have hi : i = k.succ := Fin.ext (by simp [k, h2])
        rw [hi, hj, symmJacobi_apply_succ_castSucc]
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · rw [symmJacobi_apply_eq_zero_of_add_one_lt_right _ _ (by omega),
            hzero.2 i j (by omega)]
        · rw [symmJacobi_apply_eq_zero_of_add_one_lt_left _ _ (by omega),
            hzero.1 i j (by omega)]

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
    ∀ (m : ℕ) {i : Fin (n + 1)}, m < i.val → (symmJacobi a b ^ m) i 0 = 0 := by
  intro m i hi; exact (isUpperHessenberg_symmJacobi a b).pow_apply_eq_zero (by simpa using hi)

/-- The entry `(i, 0)` of `J ^ i` is `∏_{j < i} b j`. -/
theorem symmJacobi_pow_val_apply_self_zero [CommSemiring R] (a : Fin (n + 1) → R)
    (b : Fin n → R)
    (i : Fin (n + 1)) :
    (symmJacobi a b ^ i.val) i 0 =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), b j := by
  rw [(isUpperHessenberg_symmJacobi a b).pow_apply_zero]
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, show ¬ n < i.val by omega, ↓reduceIte, mul_one]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j.val < i.val <;> simp [hj]

/-- The determinant of the Krylov matrix is `∏ j : Fin n, b j ^ (n - j.val)`. -/
theorem det_krylovMatrix_symmJacobi [CommRing R] (a : Fin (n + 1) → R) (b : Fin n → R) :
    (krylovMatrix (symmJacobi a b) (Pi.single 0 1)).det =
      ∏ j : Fin n, b j ^ (n - j.val) := by
  rw [Matrix.det_of_isUpperTriangular
    (isUpperHessenberg_symmJacobi a b).isUpperTriangular_krylovMatrix]
  simp only [krylovMatrix_apply, mulVec_single_one, col_apply,
    symmJacobi_pow_val_apply_self_zero]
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
  rw [pow_succ']
  change ((symmJacobi a b * (symmJacobi a b ^ m)).col j) i = _
  rw [col_mul_eq_mulVec_col]
  let upper : ℕ → R := fun k => if h : k < n then b ⟨k, h⟩ else 0
  let diagonal : ℕ → R := fun k => if h : k < n + 1 then a ⟨k, h⟩ else 0
  let lower : ℕ → R := fun k => if h : k - 1 < n then b ⟨k - 1, h⟩ else 0
  let w : ℕ → R := fun k =>
    if h : k < n + 1 then (symmJacobi a b ^ m) ⟨k, h⟩ j else 0
  have hw : w (n + 1) = 0 := by simp [w]
  have hcol : (symmJacobi a b ^ m).col j = fun k : Fin (n + 1) => w k.val := by
    funext k
    simp [w]
    omega
  rw [hcol]
  conv_lhs => arg 1; rw [symmJacobi_eq_jacobiMatrix]
  refine Fin.cases ?_ (fun i => ?_) i
  · have hrow := jacobiMatrix_mulVec_apply_zero upper diagonal lower hw (by omega)
    by_cases hn : n = 0
    · subst n
      simpa [upper, diagonal, lower, w] using hrow
    · have hn' : 0 < n := by omega
      have hn'' : 1 ≤ n := by omega
      simpa [upper, diagonal, lower, w, hn', hn''] using hrow
  · have hrow := jacobiMatrix_mulVec_apply_succ upper diagonal lower
      (i := i.val) hw (by omega)
    by_cases hi : i.val + 1 < n
    · have hi' : i.val + 2 ≤ n := by omega
      have hrow' :
          (jacobiMatrix upper diagonal lower (n + 1) *ᵥ fun k => w k)
              ⟨i.val + 1, by omega⟩ =
            b i * (symmJacobi a b ^ m) ⟨i.val, by omega⟩ j +
              a ⟨i.val + 1, by omega⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ j +
              b ⟨i.val + 1, hi⟩ * (symmJacobi a b ^ m) ⟨i.val + 2, by omega⟩ j := by
        simpa [upper, diagonal, lower, w, hi, hi'] using hrow
      calc
        _ = b i * (symmJacobi a b ^ m) ⟨i.val, by omega⟩ j +
            a ⟨i.val + 1, by omega⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ j +
            b ⟨i.val + 1, hi⟩ * (symmJacobi a b ^ m) ⟨i.val + 2, by omega⟩ j := hrow'
        _ = _ := by
          simp [Fin.succ, hi]
          ac_rfl
    · have hrow' :
          (jacobiMatrix upper diagonal lower (n + 1) *ᵥ fun k => w k)
              ⟨i.val + 1, by omega⟩ =
            b i * (symmJacobi a b ^ m) ⟨i.val, by omega⟩ j +
              a ⟨i.val + 1, by omega⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ j := by
        simpa [upper, diagonal, lower, w, hi] using hrow
      calc
        _ = b i * (symmJacobi a b ^ m) ⟨i.val, by omega⟩ j +
            a ⟨i.val + 1, by omega⟩ * (symmJacobi a b ^ m) ⟨i.val + 1, by omega⟩ j := hrow'
        _ = _ := by
          simp [Fin.succ, hi]
          ac_rfl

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

/-- Any eigenvector of a Jacobi matrix with nonzero subdiagonal entries whose first coordinate
vanishes is the zero vector. -/
theorem eq_zero_of_mulVec_symmJacobi_eq_smul_of_apply_zero {K : Type*} [CommRing K] [IsDomain K]
    {a : Fin (n + 1) → K} {b : Fin n → K} (hb : ∀ k, b k ≠ 0) {μ : K}
    {v : Fin (n + 1) → K} (hv : symmJacobi a b *ᵥ v = μ • v) (h0 : v 0 = 0) :
    v = 0 := by
  let a' : ℕ → K := fun k => if h : k < n + 1 then a ⟨k, h⟩ else 0
  let b' : ℕ → K := fun k => if h : k < n then b ⟨k, h⟩ else 0
  have hb' : ∀ k < n, b' k ≠ 0 := fun k hk => by simpa [b', hk] using hb ⟨k, hk⟩
  have hmatrix : symmJacobi a b =
      jacobiMatrix b' a' (fun k => b' (k - 1)) (n + 1) := by
    simpa [a', b'] using symmJacobi_eq_jacobiMatrix a b
  refine eq_zero_of_jacobiMatrix_mulVec_eq_smul b' a' (fun k ↦ b' (k - 1))
    (θ := μ) ?_ ?_ h0
  · intro i hi x hx
    exact (mul_eq_zero.mp hx).resolve_right (hb' i hi)
  · rwa [← hmatrix]

/-- Every nonzero eigenvector of a Jacobi matrix with nonzero subdiagonal entries has nonzero
first coordinate. -/
theorem apply_zero_ne_zero_of_mulVec_symmJacobi_eq_smul {K : Type*} [CommRing K] [IsDomain K]
    {a : Fin (n + 1) → K} {b : Fin n → K} (hb : ∀ k, b k ≠ 0) {μ : K}
    {v : Fin (n + 1) → K} (hv : symmJacobi a b *ᵥ v = μ • v) (hne : v ≠ 0) :
    v 0 ≠ 0 :=
  fun h0 => hne (eq_zero_of_mulVec_symmJacobi_eq_smul_of_apply_zero hb hv h0)

end Eigenvectors

end TauCeti
