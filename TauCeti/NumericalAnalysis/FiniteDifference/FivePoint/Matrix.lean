/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.TridiagonalToeplitz
public import TauCeti.Analysis.Normed.Ring.StableSequence
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# The five-point matrix

The five-point matrix `fivePointMatrix N` is the matrix of `-Δ_h` on the `(N - 1)²` interior
points of the unit square with mesh `h = 1 / N` and zero boundary values: the Kronecker sum
`N² (T ⊗ 1 + 1 ⊗ T)` with `T = tridiag(-1, 2, -1)` of order `N - 1`. The grid sines
`gridSine N (j, k)`, the products `2h sin ((j + 1) π x) sin ((k + 1) π y)` at the interior points,
form an orthonormal eigenbasis, with eigenvalues `4 h⁻² (sin² ((j + 1) π h / 2) +
sin² ((k + 1) π h / 2))`. For `N ≥ 2` the matrix is positive definite, its spectral norm is the
largest eigenvalue `8 h⁻² cos² (π h / 2)`, the spectral norm of its inverse is the reciprocal of
the smallest eigenvalue `8 h⁻² sin² (π h / 2)`, and its spectral condition number is
`cot² (π h / 2)`.

The norms come from the factorization `A = V D Vᵀ`, where the orthogonal matrix `V` has the grid
sines as columns and `D` is the diagonal matrix of eigenvalues: the spectral norm is invariant
under orthogonal factors, and the norm of a diagonal matrix is the largest absolute value of its
entries.

## Main definitions

* `TauCeti.fivePointMatrix N`: the five-point matrix `N² (T ⊗ 1 + 1 ⊗ T)`.
* `TauCeti.gridSine N (j, k)`: the grid sine `2h sin ((j + 1) π x) sin ((k + 1) π y)`.

## Main results

* `TauCeti.fivePointMatrix_apply`: the entries of `fivePointMatrix N`: `4 N²` on the diagonal,
  `-N²` between nearest neighbours, and `0` elsewhere.
* `TauCeti.fivePointMatrix_mulVec_gridSine`: the grid sines are orthonormal eigenvectors.
* `TauCeti.fivePointMatrix_posDef_and_norm`: positive definiteness, the spectral norms of the
  matrix and its inverse, and the condition number `cot² (π h / 2)`.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed.,
  Applied Mathematical Sciences 95, Springer, 2016, Theorem 3.1, pp. 35-36, and Lemma 3.2, p. 36.
* A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*, 2nd ed.,
  Cambridge University Press, 2008, Lemma 8.1, p. 151.
-/

public section

noncomputable section

open Matrix Real

namespace TauCeti

/-- The matrix of `-Δ_h` on the `(N - 1)²` interior points of the unit square with mesh
`h = 1 / N` and zero boundary values: `N² (T ⊗ 1 + 1 ⊗ T)` with `T = tridiag(-1, 2, -1)`. -/
def fivePointMatrix (N : ℕ) :
    Matrix (Fin (N - 1) × Fin (N - 1)) (Fin (N - 1) × Fin (N - 1)) ℝ :=
  ((N : ℝ) ^ 2) • (kronecker (tridiagonalToeplitz (N - 1) 2 (-1)) 1 +
    kronecker 1 (tridiagonalToeplitz (N - 1) 2 (-1)))

/-- The defining formula of `TauCeti.fivePointMatrix`. -/
theorem fivePointMatrix_def (N : ℕ) :
    fivePointMatrix N = ((N : ℝ) ^ 2) • (kronecker (tridiagonalToeplitz (N - 1) 2 (-1)) 1 +
      kronecker 1 (tridiagonalToeplitz (N - 1) 2 (-1))) :=
  (rfl)

/-- The entries of the five-point matrix: `4 N²` on the diagonal, `-N²` between nearest neighbours
on the grid (points with one coordinate equal and the other differing by `1`), and `0` between
all other points. -/
theorem fivePointMatrix_apply (N : ℕ) (p q : Fin (N - 1) × Fin (N - 1)) :
    fivePointMatrix N p q = if p = q then 4 * (N : ℝ) ^ 2 else
      if p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∨
        p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) then -(N : ℝ) ^ 2 else 0 := by
  simp only [fivePointMatrix_def, kronecker, Matrix.smul_apply, Matrix.add_apply,
    kroneckerMap_apply, tridiagonalToeplitz_apply, Matrix.one_apply, smul_eq_mul, Prod.ext_iff]
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2
  · simp only [h₁, h₂, and_self, ite_true]
    ring
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

/-- The diagonal entries of the five-point matrix are `4 N²`. -/
@[simp]
theorem fivePointMatrix_apply_self (N : ℕ) (p : Fin (N - 1) × Fin (N - 1)) :
    fivePointMatrix N p p = 4 * (N : ℝ) ^ 2 := by
  rw [fivePointMatrix_apply, ite_eq_left rfl]

/-- The five-point matrix is symmetric. -/
theorem isSymm_fivePointMatrix (N : ℕ) : (fivePointMatrix N).IsSymm := by
  ext p q
  simp only [transpose_apply, fivePointMatrix_apply]
  grind

/-- The off-diagonal entries of the five-point matrix are nonpositive. -/
theorem fivePointMatrix_apply_nonpos {N : ℕ} {p q : Fin (N - 1) × Fin (N - 1)} (hpq : p ≠ q) :
    fivePointMatrix N p q ≤ 0 := by
  rw [fivePointMatrix_apply, ite_eq_right hpq]
  split_ifs <;> simp

/-- The row sums of the five-point matrix: `4 N²`, less `N²` for each of the four neighbours that
is an interior point. -/
theorem sum_fivePointMatrix_apply (N : ℕ) (p : Fin (N - 1) × Fin (N - 1)) :
    ∑ q, fivePointMatrix N p q = (N : ℝ) ^ 2 *
      ((2 + (if 0 < p.1.val then -1 else 0) + if p.1.val + 1 < N - 1 then -1 else 0) +
        (2 + (if 0 < p.2.val then -1 else 0) + if p.2.val + 1 < N - 1 then -1 else 0)) := by
  -- Each Kronecker term contributes the row sum of the one-dimensional matrix.
  have h : ∑ q, fivePointMatrix N p q = (N : ℝ) ^ 2 *
      (∑ j, tridiagonalToeplitz (N - 1) 2 (-1 : ℝ) p.1 j +
        ∑ j, tridiagonalToeplitz (N - 1) 2 (-1 : ℝ) p.2 j) := by
    simp only [fivePointMatrix_def, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.add_apply,
      kronecker, kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul, mul_one,
      one_mul, mul_zero, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const_zero, ← Finset.mul_sum]
  rw [h, sum_tridiagonalToeplitz_apply, sum_tridiagonalToeplitz_apply]

/-- The row sums of the five-point matrix are nonnegative. -/
theorem sum_fivePointMatrix_apply_nonneg (N : ℕ) (p : Fin (N - 1) × Fin (N - 1)) :
    0 ≤ ∑ q, fivePointMatrix N p q := by
  rw [sum_fivePointMatrix_apply]
  refine mul_nonneg (sq_nonneg _) ?_
  split_ifs <;> norm_num

/-- The grid sine `2h sin ((j + 1) π x) sin ((k + 1) π y)` at the interior points
`(x, y) = ((p + 1) h, (q + 1) h)` of the unit square, `h = 1 / N`, indexed from `0`. -/
def gridSine (N : ℕ) (jk : Fin (N - 1) × Fin (N - 1)) : Fin (N - 1) × Fin (N - 1) → ℝ :=
  fun pq ↦ 2 / N * sin (π * ((jk.1 : ℝ) + 1) * ((pq.1 : ℝ) + 1) / N) *
    sin (π * ((jk.2 : ℝ) + 1) * ((pq.2 : ℝ) + 1) / N)

/-- The defining formula of `TauCeti.gridSine`. -/
theorem gridSine_apply (N : ℕ) (jk pq : Fin (N - 1) × Fin (N - 1)) :
    gridSine N jk pq = 2 / N * sin (π * ((jk.1 : ℝ) + 1) * ((pq.1 : ℝ) + 1) / N) *
      sin (π * ((jk.2 : ℝ) + 1) * ((pq.2 : ℝ) + 1) / N) :=
  (rfl)

/-- With an index `j : Fin (N - 1)` at hand, `N - 1 + 1 = N` in `ℝ`. -/
private theorem cast_sub_one_add_one {N : ℕ} (j : Fin (N - 1)) : (((N - 1 : ℕ) : ℝ) + 1) = N := by
  have : 1 ≤ N := by have := j.isLt; omega
  rw [Nat.cast_sub this, Nat.cast_one, sub_add_cancel]

/-- The grid sine is `2h` times the product of two discrete sine vectors. -/
theorem gridSine_eq (N : ℕ) (jk pq : Fin (N - 1) × Fin (N - 1)) :
    gridSine N jk pq = 2 / N * sineVector (N - 1) jk.1 pq.1 * sineVector (N - 1) jk.2 pq.2 := by
  rw [gridSine_apply, sineVector_apply, sineVector_apply, cast_sub_one_add_one jk.1]

/-- The eigenvalue of the five-point matrix at the grid sine `gridSine N (j, k)`. -/
private def fivePointEigenvalue (N : ℕ) (jk : Fin (N - 1) × Fin (N - 1)) : ℝ :=
  4 * (N : ℝ) ^ 2 * (sin (π * ((jk.1 : ℝ) + 1) / (2 * N)) ^ 2 +
    sin (π * ((jk.2 : ℝ) + 1) / (2 * N)) ^ 2)

/-- **The eigenpairs of the five-point matrix** (Hackbusch, Theorem 3.1): the grid sines form an
orthonormal family of eigenvectors, with eigenvalues `4h⁻² (sin² ((j + 1) π h / 2) +
sin² ((k + 1) π h / 2))`. -/
theorem fivePointMatrix_mulVec_gridSine (N : ℕ) (jk : Fin (N - 1) × Fin (N - 1)) :
    fivePointMatrix N *ᵥ gridSine N jk =
        (4 * (N : ℝ) ^ 2 * (sin (π * ((jk.1 : ℝ) + 1) / (2 * N)) ^ 2 +
          sin (π * ((jk.2 : ℝ) + 1) / (2 * N)) ^ 2)) • gridSine N jk ∧
      ∀ jk', gridSine N jk ⬝ᵥ gridSine N jk' = if jk = jk' then 1 else 0 := by
  have hg : gridSine N jk = (2 / N : ℝ) • fun rs ↦ sineVector (N - 1) jk.1 rs.1 *
      sineVector (N - 1) jk.2 rs.2 := by
    funext rs
    rw [gridSine_eq, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨?_, fun jk' ↦ ?_⟩
  · rw [hg, fivePointMatrix_def]
    simp only [mulVec_smul, smul_mulVec, add_mulVec, kronecker, kronecker_mulVec_mul,
      one_mulVec, tridiagonalToeplitz_two_neg_one_mulVec_sineVector, cast_sub_one_add_one jk.1]
    funext rs
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  · have hN : (N : ℝ) ≠ 0 := by
      rw [← cast_sub_one_add_one jk.1]
      positivity
    have key : gridSine N jk ⬝ᵥ gridSine N jk' = 4 / N ^ 2 *
        ((sineVector (N - 1) jk.1 ⬝ᵥ sineVector (N - 1) jk'.1) *
          (sineVector (N - 1) jk.2 ⬝ᵥ sineVector (N - 1) jk'.2)) := by
      simp only [dotProduct, gridSine_eq, Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [key, sineVector_dotProduct, sineVector_dotProduct, cast_sub_one_add_one jk.1]
    by_cases h : jk = jk'
    · subst h
      simp only [ite_true]
      field_simp
      norm_num
    · have h' : jk.1 ≠ jk'.1 ∨ jk.2 ≠ jk'.2 := by
        rw [Prod.ext_iff] at h
        tauto
      rcases h' with h' | h' <;> simp [h, h']

section Norm

open scoped Matrix.Norms.L2Operator

/-- The matrix whose columns are the grid sines. -/
private def gridSineMatrix (N : ℕ) :
    Matrix (Fin (N - 1) × Fin (N - 1)) (Fin (N - 1) × Fin (N - 1)) ℝ :=
  of fun pq jk ↦ gridSine N jk pq

/-- The grid sines are orthonormal: `Vᵀ V = 1`. -/
private theorem transpose_gridSineMatrix_mul (N : ℕ) :
    (gridSineMatrix N)ᵀ * gridSineMatrix N = 1 := by
  ext jk jk'
  rw [Matrix.one_apply, ← (fivePointMatrix_mulVec_gridSine N jk).2 jk', Matrix.mul_apply,
    dotProduct]
  simp only [transpose_apply, gridSineMatrix, of_apply]

/-- The grid sines form an orthonormal basis: `V Vᵀ = 1`. -/
private theorem gridSineMatrix_mul_transpose (N : ℕ) :
    gridSineMatrix N * (gridSineMatrix N)ᵀ = 1 :=
  mul_eq_one_comm.1 (transpose_gridSineMatrix_mul N)

/-- The grid sines diagonalize the five-point matrix: `A = V D Vᵀ`. -/
private theorem fivePointMatrix_eq (N : ℕ) :
    fivePointMatrix N =
      gridSineMatrix N * diagonal (fivePointEigenvalue N) * (gridSineMatrix N)ᵀ := by
  have hAV : fivePointMatrix N * gridSineMatrix N =
      gridSineMatrix N * diagonal (fivePointEigenvalue N) := by
    ext pq jk
    have h := congrFun (fivePointMatrix_mulVec_gridSine N jk).1 pq
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [gridSineMatrix, of_apply]
    rw [h, fivePointEigenvalue, mul_comm]
  rw [← hAV, Matrix.mul_assoc, gridSineMatrix_mul_transpose, Matrix.mul_one]

/-- The matrix of grid sines is orthogonal, a unitary element of the real matrices. -/
private theorem gridSineMatrix_mem_unitary (N : ℕ) :
    gridSineMatrix N ∈
      unitary (Matrix (Fin (N - 1) × Fin (N - 1)) (Fin (N - 1) × Fin (N - 1)) ℝ) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact ⟨transpose_gridSineMatrix_mul N, gridSineMatrix_mul_transpose N⟩

/-- Conjugation by the orthogonal matrix of grid sines preserves the spectral norm. -/
private theorem norm_gridSineMatrix_mul_mul (N : ℕ)
    (D : Matrix (Fin (N - 1) × Fin (N - 1)) (Fin (N - 1) × Fin (N - 1)) ℝ) :
    ‖gridSineMatrix N * D * (gridSineMatrix N)ᵀ‖ = ‖D‖ := by
  have hU := gridSineMatrix_mem_unitary N
  have hU' := Unitary.star_mem hU
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU'
  rw [CStarRing.norm_mul_mem_unitary _ hU', CStarRing.norm_mem_unitary_mul _ hU]

/-- The spectral norm of `V diag(e) Vᵀ`, for a nonnegative vector `e` with largest entry `c`,
is `c`. -/
private theorem norm_gridSineMatrix_mul_diagonal_mul {N : ℕ}
    {e : Fin (N - 1) × Fin (N - 1) → ℝ} {c : ℝ} (he : ∀ jk, 0 ≤ e jk)
    (hc : IsGreatest (Set.range e) c) :
    ‖gridSineMatrix N * diagonal e * (gridSineMatrix N)ᵀ‖ = c := by
  obtain ⟨⟨jk₀, h₀⟩, hle⟩ := hc
  have : Nonempty (Fin (N - 1) × Fin (N - 1)) := ⟨jk₀⟩
  rw [norm_gridSineMatrix_mul_mul, l2_opNorm_diagonal]
  refine (IsGreatest.pi_norm e).unique ⟨⟨jk₀, (Real.norm_of_nonneg (he jk₀)).trans h₀⟩, ?_⟩
  rintro _ ⟨jk, rfl⟩
  exact (Real.norm_of_nonneg (he jk)).trans_le (hle ⟨jk, rfl⟩)

/-- The sines `sin ((j + 1) π / (2N))` lie between `sin (π / (2N))` and `cos (π / (2N))`. -/
private theorem sin_mem_Icc {N : ℕ} (j : Fin (N - 1)) :
    sin (π * ((j : ℝ) + 1) / (2 * N)) ∈ Set.Icc (sin (π / (2 * N))) (cos (π / (2 * N))) := by
  refine sin_pi_mul_div_two_mul_mem_Icc (by simp) ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ (N - 1 : ℕ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  linarith [cast_sub_one_add_one j]

/-- The eigenvalues of the five-point matrix lie between `8h⁻² sin² (π h / 2) > 0` and
`8h⁻² cos² (π h / 2)`. -/
private theorem fivePointEigenvalue_mem_Icc {N : ℕ} (jk : Fin (N - 1) × Fin (N - 1)) :
    0 < 8 * (N : ℝ) ^ 2 * sin (π / (2 * N)) ^ 2 ∧
      8 * (N : ℝ) ^ 2 * sin (π / (2 * N)) ^ 2 ≤ fivePointEigenvalue N jk ∧
      fivePointEigenvalue N jk ≤ 8 * (N : ℝ) ^ 2 * cos (π / (2 * N)) ^ 2 := by
  obtain ⟨h1, h2⟩ := sin_mem_Icc jk.1
  obtain ⟨h3, h4⟩ := sin_mem_Icc jk.2
  have hN₁ : (1 : ℝ) ≤ N := by
    rw [← cast_sub_one_add_one jk.1]
    simp
  have h0 : 0 < sin (π / (2 * N)) := sin_pi_div_pos (by linarith)
  have hN : (0 : ℝ) < N ^ 2 := by positivity
  have ha := pow_le_pow_left₀ h0.le h1 2
  have hb := pow_le_pow_left₀ h0.le h3 2
  have hc := pow_le_pow_left₀ (h0.le.trans h1) h2 2
  have hd := pow_le_pow_left₀ (h0.le.trans h3) h4 2
  refine ⟨by positivity, ?_, ?_⟩ <;> rw [fivePointEigenvalue]
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) hN.le]
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add hc hd) hN.le]

/-- The largest eigenvalue `8h⁻² cos² (π h / 2)` of the five-point matrix, at `(N - 2, N - 2)`. -/
private theorem fivePointEigenvalue_last {N : ℕ} (hN : 2 ≤ N) :
    fivePointEigenvalue N (⟨N - 2, by omega⟩, ⟨N - 2, by omega⟩) =
      8 * (N : ℝ) ^ 2 * cos (π / (2 * N)) ^ 2 := by
  have h : π * (((N - 2 : ℕ) : ℝ) + 1) / (2 * N) = π / 2 - π / (2 * N) := by
    have : (0 : ℝ) < N := by positivity
    rw [Nat.cast_sub hN]
    field_simp
    ring
  simp only [fivePointEigenvalue, h, sin_pi_div_two_sub]
  ring

/-- **Extreme eigenvalues and conditioning of the five-point matrix** (Hackbusch, Lemma 3.2): for
`N ≥ 2` the five-point matrix is positive definite, its spectral norm is `8h⁻² cos² (π h / 2)`,
the spectral norm of its inverse is `h² / (8 sin² (π h / 2))`, and its spectral condition number
is `cot² (π h / 2)`. -/
theorem fivePointMatrix_posDef_and_norm (N : ℕ) (hN : 2 ≤ N) :
    (fivePointMatrix N).PosDef ∧
      ‖fivePointMatrix N‖ = 8 * (N : ℝ) ^ 2 * cos (π / (2 * N)) ^ 2 ∧
      ‖(fivePointMatrix N)⁻¹‖ = 1 / (8 * (N : ℝ) ^ 2 * sin (π / (2 * N)) ^ 2) ∧
      conditionNumber (fivePointMatrix N) = cot (π / (2 * N)) ^ 2 := by
  set V := gridSineMatrix N
  set d := fivePointEigenvalue N
  have hA : fivePointMatrix N = V * diagonal d * Vᵀ := fivePointMatrix_eq N
  have hV : V * Vᵀ = 1 := gridSineMatrix_mul_transpose N
  have hpos (jk) : 0 < d jk :=
    (fivePointEigenvalue_mem_Icc jk).1.trans_le (fivePointEigenvalue_mem_Icc jk).2.1
  let i₀ : Fin (N - 1) := ⟨0, by omega⟩
  let i₁ : Fin (N - 1) := ⟨N - 2, by omega⟩
  -- The extreme eigenvalues sit at `(0, 0)` and `(N - 2, N - 2)`.
  have hd₀ : d (i₀, i₀) = 8 * (N : ℝ) ^ 2 * sin (π / (2 * N)) ^ 2 := by
    simp only [d, fivePointEigenvalue, i₀, Nat.cast_zero, zero_add, mul_one]
    ring
  have hd₁ : d (i₁, i₁) = 8 * (N : ℝ) ^ 2 * cos (π / (2 * N)) ^ 2 :=
    fivePointEigenvalue_last hN
  have hinv : (fivePointMatrix N)⁻¹ = V * diagonal d⁻¹ * Vᵀ := by
    apply inv_eq_right_inv
    have hD : diagonal d * diagonal d⁻¹ = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun jk ↦ mul_inv_cancel₀ (hpos jk).ne')
    calc fivePointMatrix N * (V * diagonal d⁻¹ * Vᵀ)
        = V * (diagonal d * (Vᵀ * V) * diagonal d⁻¹) * Vᵀ := by
          simp only [hA, Matrix.mul_assoc]
      _ = 1 := by rw [transpose_gridSineMatrix_mul, Matrix.mul_one, hD, Matrix.mul_one, hV]
  have hnorm : ‖fivePointMatrix N‖ = 8 * (N : ℝ) ^ 2 * cos (π / (2 * N)) ^ 2 := by
    rw [hA]
    refine norm_gridSineMatrix_mul_diagonal_mul (fun jk ↦ (hpos jk).le) ⟨⟨_, hd₁⟩, ?_⟩
    rintro _ ⟨jk, rfl⟩
    exact (fivePointEigenvalue_mem_Icc jk).2.2
  have hnorm' : ‖(fivePointMatrix N)⁻¹‖ = 1 / (8 * (N : ℝ) ^ 2 * sin (π / (2 * N)) ^ 2) := by
    rw [hinv]
    refine norm_gridSineMatrix_mul_diagonal_mul (fun jk ↦ inv_nonneg.2 (hpos jk).le)
      ⟨⟨(i₀, i₀), by rw [Pi.inv_apply, hd₀, one_div]⟩, ?_⟩
    rintro _ ⟨jk, rfl⟩
    rw [Pi.inv_apply, ← one_div]
    exact one_div_le_one_div_of_le (fivePointEigenvalue_mem_Icc jk).1
      (fivePointEigenvalue_mem_Icc jk).2.1
  refine ⟨?_, hnorm, hnorm', ?_⟩
  · have hinj : Function.Injective V.vecMul := fun x y h ↦ by
      simpa [vecMul_vecMul, hV] using congrArg (· ᵥ* Vᵀ) h
    have := (posDef_diagonal_iff.2 hpos).mul_mul_conjTranspose_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, ← hA] at this
  · have hsin := (fivePointEigenvalue_mem_Icc (i₀, i₀)).1.ne'
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [conditionNumber_def, ← nonsing_inv_eq_ringInverse, hnorm, hnorm', cot_eq_cos_div_sin]
    field_simp [hsin]

end Norm

end TauCeti
