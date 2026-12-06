/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.FieldTheory.Minpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Algebra.Polynomial.HasseDeriv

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
