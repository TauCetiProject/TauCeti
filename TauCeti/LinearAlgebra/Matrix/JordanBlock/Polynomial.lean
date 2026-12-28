/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.LinearAlgebra.Matrix.Block.Polynomial
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Polynomials at a Jordan block and the index

A polynomial `p` evaluated at the Jordan block `J_k(μ)` is the upper triangular Toeplitz matrix
with the normalized derivatives `p⁽ʲ⁾(μ) / j!` on its `j`-th superdiagonal. The minimal
polynomial of `J_k(μ)` is `(X - μ)ᵏ`, so over a field, for `k > 0`, its spectrum is `{μ}` and the
index of `μ`, its multiplicity as a root of the minimal polynomial, is `k`.

## Main definitions

* `TauCeti.jetToeplitz k c`: the upper triangular Toeplitz matrix of order `k` with entry
  `c (j - i) / (j - i)!` at `(i, j)` for `i ≤ j`.
* `TauCeti.jordanIndex A μ`: the multiplicity of `μ` as a root of the minimal polynomial of `A`;
  over a field it is positive exactly at the eigenvalues (`TauCeti.jordanIndex_pos_iff`).

## Main results

* `TauCeti.aeval_superdiagonalShift_apply`: a polynomial at the superdiagonal shift has its
  coefficients on the superdiagonals.
* `TauCeti.aeval_jordanBlock_apply_hasseDeriv`, `TauCeti.aeval_jordanBlock`: a polynomial at a
  Jordan block is the Toeplitz matrix of its Hasse, or normalized, derivatives.
* `TauCeti.aeval_eq_aeval_iff_eval_iterate_derivative_eq`: over an algebraically closed field of
  characteristic zero, `p(A) = q(A)` exactly when `p` and `q` have the same derivatives below the
  index at every eigenvalue of `A`.
* `Matrix.jordanIndex_le_rootMultiplicity_charpoly`: over a field, the index is bounded by the
  algebraic multiplicity.
* `Matrix.jordanIndex_fromBlocks_zero₂₁_le_add`: over a field, the index of a block upper
  triangular matrix is at most the sum of the indices of the diagonal blocks.
* `TauCeti.jordanIndex_diagonal_le_one`: every index of a diagonal matrix over an integral domain
  is at most one.
* `TauCeti.minpoly_jordanBlock`: the minimal polynomial of `J_k(μ)` is `(X - μ)ᵏ`.
* `TauCeti.spectrum_jordanBlock`: over a field, for `k > 0`, the spectrum of `J_k(μ)` is `{μ}`
  and the index of `μ` is `k`.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Def. 1.2 and (1.4),
  p. 3.

The evaluation formulas are adapted from `NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`
of [lean-NASC](https://github.com/bjbraams/lean-NASC) (`aeval_jordanBlock_zero_apply`,
`aeval_jordanBlock_apply_hasseDeriv`, `aeval_jordanBlock_apply`).
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {R K : Type*}

/-- A polynomial at the superdiagonal shift has the coefficient `p.coeff m` on its `m`-th
superdiagonal and `0` below the diagonal. -/
theorem aeval_superdiagonalShift_apply [CommSemiring R] {k : ℕ} (p : R[X]) (i j : Fin k) :
    aeval (superdiagonalShift k : Matrix (Fin k) (Fin k) R) p i j =
      if i ≤ j then p.coeff ((j : ℕ) - i) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, hp, hq]
    split_ifs <;> simp
  | monomial m c =>
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.smul_apply, superdiagonalShift_pow_apply]
    by_cases hij : i ≤ j
    · have h : (j : ℕ) = i + m ↔ m = (j : ℕ) - i := by rw [Fin.le_def] at hij; omega
      by_cases hm : m = (j : ℕ) - i <;> simp [hij, h, hm, coeff_monomial]
    · have h : (j : ℕ) ≠ i + m := by rw [Fin.le_def] at hij; omega
      simp [hij, h]

/-- A polynomial at a Jordan block is the upper triangular Toeplitz matrix of its Hasse
derivatives at the eigenvalue: the entry `(i, j)` is `(hasseDeriv (j - i) p).eval μ` for `i ≤ j`
and `0` otherwise. -/
theorem aeval_jordanBlock_apply_hasseDeriv [CommSemiring R] {k : ℕ} (p : R[X]) (μ : R)
    (i j : Fin k) :
    aeval (jordanBlock k μ) p i j =
      if i ≤ j then (hasseDeriv ((j : ℕ) - i) p).eval μ else 0 := by
  have ht : aeval (jordanBlock k μ) p = aeval (superdiagonalShift k) (taylor μ p) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C,
      jordanBlock_eq_algebraMap_add_superdiagonalShift, add_comm]
  rw [ht, aeval_superdiagonalShift_apply, taylor_coeff]

/-- The upper triangular Toeplitz matrix of order `k` of a jet `c`, with entry
`c (j - i) / (j - i)!` at `(i, j)` for `i ≤ j` and `0` below the diagonal: the value at a Jordan
block of order `k` of a function with derivatives `c j` at the eigenvalue. -/
def jetToeplitz [DivisionSemiring K] (k : ℕ) (c : ℕ → K) : Matrix (Fin k) (Fin k) K :=
  of fun i j ↦ if i ≤ j then c ((j : ℕ) - i) / (((j : ℕ) - i).factorial : K) else 0

/-- The entries of the Toeplitz matrix of a jet. -/
@[simp low]
theorem jetToeplitz_apply [DivisionSemiring K] (k : ℕ) (c : ℕ → K) (i j : Fin k) :
    jetToeplitz k c i j =
      if i ≤ j then c ((j : ℕ) - i) / (((j : ℕ) - i).factorial : K) else 0 :=
  (rfl)

/-- The Toeplitz matrix of order `k` of a jet depends only on its first `k` terms. -/
theorem jetToeplitz_congr [DivisionSemiring K] {k : ℕ} {c c' : ℕ → K}
    (h : ∀ j < k, c j = c' j) : jetToeplitz k c = jetToeplitz k c' := by
  ext i j
  rw [jetToeplitz_apply, jetToeplitz_apply, h _ (by omega)]

/-- **Polynomials at a Jordan block.** Over a field of characteristic zero, `p(J_k(μ))` is the
Toeplitz matrix of the derivatives `p⁽ʲ⁾(μ)`, divided by `j!`. -/
theorem aeval_jordanBlock [Semifield K] [CharZero K] (k : ℕ) (μ : K) (p : K[X]) :
    aeval (jordanBlock k μ) p = jetToeplitz k (fun j ↦ (derivative^[j] p).eval μ) := by
  ext i j
  rw [aeval_jordanBlock_apply_hasseDeriv, jetToeplitz_apply]
  split_ifs
  · rw [eval_iterate_derivative_eq_factorial_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero _)]
  · rfl

/-- The index of `μ` for a square matrix `A`: the multiplicity of `μ` as a root of the minimal
polynomial of `A`. It is `0` when `μ` is not a root of the minimal polynomial. -/
noncomputable def jordanIndex [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (μ : R) : ℕ :=
  (minpoly R A).rootMultiplicity μ

/-- The index is the root multiplicity in the minimal polynomial. -/
theorem jordanIndex_def [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R)
    (μ : R) : jordanIndex A μ = (minpoly R A).rootMultiplicity μ :=
  (rfl)

/-- A split minimal polynomial factors into linear factors
with exponents given by the Jordan indices. -/
theorem _root_.Matrix.minpoly_eq_prod_X_sub_C_pow_jordanIndex
    [CommRing K] [IsDomain K] [DecidableEq K]
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K)
    (hs : (minpoly K A).Splits) :
    minpoly K A = ∏ μ ∈ (minpoly K A).roots.toFinset, (X - C μ) ^ jordanIndex A μ := by
  conv_lhs => rw [hs.eq_prod_roots_of_monic
    (minpoly.monic (Matrix.isIntegral A)), prod_multiset_root_eq_finset_root]
  simp only [jordanIndex_def]

/-- Over a field, the index of `μ` is positive exactly when `μ` is an eigenvalue. -/
theorem jordanIndex_pos_iff [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (μ : K) : 0 < jordanIndex A μ ↔ μ ∈ spectrum K A := by
  rw [jordanIndex_def, rootMultiplicity_pos (minpoly.ne_zero (Matrix.isIntegral A)),
    ← minpoly.algEquiv_eq toLinAlgEquiv' A, ← Module.End.hasEigenvalue_iff_isRoot,
    Module.End.hasEigenvalue_iff_mem_spectrum, AlgEquiv.spectrum_eq]

/-- Over a field, the index of `μ` vanishes exactly when `μ` is not an eigenvalue. -/
theorem jordanIndex_eq_zero_iff [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (μ : K) : jordanIndex A μ = 0 ↔ μ ∉ spectrum K A := by
  rw [← jordanIndex_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- When the minimal polynomial of `B` divides that of `A`, every index for `B` is at most the
corresponding index for `A`. -/
theorem jordanIndex_le_of_minpoly_dvd [CommRing R] [Nontrivial R] {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n R} {B : Matrix m m R}
    (h : minpoly R B ∣ minpoly R A) (μ : R) : jordanIndex B μ ≤ jordanIndex A μ :=
  rootMultiplicity_le_rootMultiplicity_of_dvd (minpoly.ne_zero (Matrix.isIntegral A)) h μ

/-- The index of `μ` for a matrix over a field is at most its multiplicity as a root of the
characteristic polynomial. -/
theorem _root_.Matrix.jordanIndex_le_rootMultiplicity_charpoly [Field K] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n K) (μ : K) :
    jordanIndex A μ ≤ A.charpoly.rootMultiplicity μ :=
  rootMultiplicity_le_rootMultiplicity_of_dvd A.charpoly_monic.ne_zero A.minpoly_dvd_charpoly μ

/-- For a block upper triangular matrix over a field, the index of `μ` is at most the sum
of its indices for the two diagonal blocks. -/
theorem _root_.Matrix.jordanIndex_fromBlocks_zero₂₁_le_add [Field K] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix m n K) (D : Matrix n n K) (μ : K) :
    jordanIndex (fromBlocks A B 0 D) μ ≤ jordanIndex A μ + jordanIndex D μ := by
  have hn := mul_ne_zero (minpoly.ne_zero (Matrix.isIntegral A))
    (minpoly.ne_zero (Matrix.isIntegral D))
  have h := rootMultiplicity_le_rootMultiplicity_of_dvd hn
    (minpoly_fromBlocks_zero₂₁_dvd_mul A B D) μ
  rw [rootMultiplicity_mul hn] at h
  exact h

/-- Every index of a diagonal matrix over an integral domain is at most one. -/
theorem jordanIndex_diagonal_le_one [CommRing R] [IsDomain R] {n : Type*} [Fintype n]
    [DecidableEq n] (d : n → R) (μ : R) : jordanIndex (diagonal d) μ ≤ 1 := by
  classical
  let s := Finset.univ.image d
  have hm : minpoly R (diagonal d) ≠ 0 := minpoly.ne_zero (Matrix.isIntegral _)
  -- The distinct diagonal entries are roots of the minimal polynomial, and the product of the
  -- `X - ν` over them annihilates the matrix, so there are no other roots.
  have hroots : ∀ ν ∈ s, (minpoly R (diagonal d)).eval ν = 0 := by
    intro ν hν
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hν
    have h := minpoly.aeval R (diagonal d)
    rw [aeval_diagonal, diagonal_eq_zero] at h
    exact congrFun h i
  have hdeg : (minpoly R (diagonal d)).natDegree ≤ s.card := by
    rw [← natDegree_finsetProd_X_sub_C_eq_card s id]
    refine natDegree_le_natDegree (minpoly.min _ _ (monic_prod_X_sub_C id s) ?_)
    rw [aeval_diagonal, diagonal_eq_zero]
    funext i
    rw [eval_prod, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
  rw [jordanIndex_def, ← count_roots,
    roots_eq_of_natDegree_le_card_of_ne_zero hroots hdeg hm]
  exact Multiset.nodup_iff_count_le_one.1 s.nodup μ

/-- Over an algebraically closed field of characteristic zero, `p(A) = 0` exactly when the
derivatives of `p` of order below the index vanish at every eigenvalue of `A`. -/
theorem aeval_eq_zero_iff_eval_iterate_derivative_eq_zero [Field K] [IsAlgClosed K] [CharZero K]
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K} {p : K[X]} :
    aeval A p = 0 ↔ ∀ μ ∈ spectrum K A, ∀ j < jordanIndex A μ, (derivative^[j] p).eval μ = 0 := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hm : minpoly K A ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  rw [← minpoly.dvd_iff, IsAlgClosed.dvd_iff_roots_le_roots hm hp, Multiset.le_iff_count]
  simp only [count_roots, ← jordanIndex_def]
  refine forall_congr' fun μ ↦ ⟨fun h _ j hj ↦ isRoot_iterate_derivative_of_lt_rootMultiplicity
    (hj.trans_le h), fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (jordanIndex A μ) with h0 | h0
  · simp [h0]
  · have := lt_rootMultiplicity_of_isRoot_iterate_derivative hp (n := jordanIndex A μ - 1)
      fun j hj ↦ h ((jordanIndex_pos_iff A μ).1 h0) j (by omega)
    omega

/-- Over an algebraically closed field of characteristic zero, `p(A) = q(A)` exactly when `p` and
`q` have the same derivatives of order below the index at every eigenvalue of `A`. -/
theorem aeval_eq_aeval_iff_eval_iterate_derivative_eq [Field K] [IsAlgClosed K] [CharZero K]
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K} {p q : K[X]} :
    aeval A p = aeval A q ↔ ∀ μ ∈ spectrum K A, ∀ j < jordanIndex A μ,
      (derivative^[j] p).eval μ = (derivative^[j] q).eval μ := by
  simp only [← sub_eq_zero (a := aeval A p), ← map_sub,
    aeval_eq_zero_iff_eval_iterate_derivative_eq_zero, iterate_derivative_sub, eval_sub,
    sub_eq_zero]

/-- The minimal polynomial of the Jordan block `J_k(μ)` is `(X - μ)ᵏ`. -/
@[simp]
theorem minpoly_jordanBlock [CommRing R] (k : ℕ) (μ : R) :
    minpoly R (jordanBlock k μ) = (X - C μ) ^ k := by
  have hN : jordanBlock k μ - algebraMap R (Matrix (Fin k) (Fin k) R) μ = superdiagonalShift k := by
    rw [jordanBlock_eq_algebraMap_add_superdiagonalShift, add_sub_cancel_left]
  refine (minpoly.unique' _ _ ((monic_X_sub_C μ).pow k)
    (by rw [map_pow, map_sub, aeval_X, aeval_C, hN, superdiagonalShift_pow_self]) fun q hq ↦
      or_iff_not_imp_right.2 fun hq0 ↦ taylor_injective μ ?_).symm
  have hqk : (taylor μ q).degree < k := by
    rw [degree_taylor]
    exact hq.trans_le (degree_le_of_natDegree_le (natDegree_pow_le_of_le k
      (natDegree_X_sub_C_le μ))) |>.trans_le (by rw [mul_one])
  ext j
  rw [map_zero, coeff_zero]
  by_cases hj : j < k
  · have h := congrFun (congrFun (not_not.1 hq0) ⟨0, by omega⟩) ⟨j, hj⟩
    rwa [aeval_jordanBlock_apply_hasseDeriv, ite_eq_left (Fin.mk_le_mk.2 (Nat.zero_le j)),
      Nat.sub_zero, ← taylor_coeff] at h
  · exact coeff_eq_zero_of_degree_lt (hqk.trans_le (by exact_mod_cast not_lt.1 hj))

/-- The index of `μ` for the Jordan block `J_k(μ)` is `k`. -/
@[simp] theorem jordanIndex_jordanBlock [CommRing R] [Nontrivial R] (k : ℕ) (μ : R) :
    jordanIndex (jordanBlock k μ) μ = k := by
  rw [jordanIndex_def, minpoly_jordanBlock, rootMultiplicity_X_sub_C_pow]

/-- A Jordan block of positive order `k` has the single eigenvalue `μ`. -/
theorem spectrum_jordanBlock_eq [Field K] {k : ℕ} (hk : 0 < k) (μ : K) :
    spectrum K (jordanBlock k μ) = {μ} := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  ext ν
  rw [spectrum.mem_iff, Set.mem_singleton_iff, jordanBlock_eq_algebraMap_add_superdiagonalShift,
    sub_add_eq_sub_sub, ← map_sub]
  have hnil : IsNilpotent (-superdiagonalShift k : Matrix (Fin k) (Fin k) K) :=
    (isNilpotent_superdiagonalShift k).neg
  constructor
  · intro h
    by_contra hne
    apply h
    rw [sub_eq_add_neg]
    exact hnil.isUnit_add_left_of_commute ((sub_ne_zero.2 hne).isUnit.map _)
      (Algebra.commute_algebraMap_left _ _).symm
  · rintro rfl
    rw [sub_self, map_zero, zero_sub]
    exact hnil.not_isUnit

/-- **The index of a Jordan block.** A Jordan block of positive order `k` has the single
eigenvalue `μ`, and the index of `μ` is `k`. -/
theorem spectrum_jordanBlock [Field K] {k : ℕ} (hk : 0 < k) (μ : K) :
    spectrum K (jordanBlock k μ) = {μ} ∧ jordanIndex (jordanBlock k μ) μ = k :=
  ⟨spectrum_jordanBlock_eq hk μ, jordanIndex_jordanBlock k μ⟩

end TauCeti
