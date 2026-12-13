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

* `TauCeti.fivePointMatrix_mulVec_gridSine`: the grid sines are orthonormal eigenvectors.
* `TauCeti.fivePointMatrix_posDef_and_norm`: positive definiteness, the spectral norms of the
  matrix and its inverse, and the condition number `cot² (π h / 2)`.

## References

* W. Hackbusch, *Elliptic Differential Equations: Theory and Numerical Treatment*, 2nd ed.,
  Springer, 2017, Theorem 3.1, pp. 35-36, and Lemma 3.2, p. 36.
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

/-- The eigenvalue `4 sin² (π (j + 1) / (2N))` of `tridiag(-1, 2, -1)` of order `N - 1` at
`sineVector (N - 1) j`. -/
private theorem tridiagonalToeplitz_mulVec_sineVector' {N : ℕ} (j : Fin (N - 1)) :
    tridiagonalToeplitz (N - 1) 2 (-1) *ᵥ sineVector (N - 1) j =
      (4 * sin (π * ((j : ℝ) + 1) / (2 * N)) ^ 2) • sineVector (N - 1) j := by
  rw [(tridiagonalToeplitz_mulVec_sineVector (N - 1) 2 (-1) j).2, cast_sub_one_add_one j]
  congr 1
  rw [show π * ((j : ℝ) + 1) / N = 2 * (π * ((j : ℝ) + 1) / (2 * N)) by ring, cos_two_mul',
    cos_sq']
  ring

/-- The eigenvalue of the five-point matrix at the grid sine `gridSine N (j, k)`. -/
def fivePointEigenvalue (N : ℕ) (jk : Fin (N - 1) × Fin (N - 1)) : ℝ :=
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
  · rw [hg, mulVec_smul, fivePointMatrix_def, smul_mulVec, add_mulVec, kronecker,
      kronecker_mulVec_mul, kronecker_mulVec_mul, one_mulVec, one_mulVec,
      tridiagonalToeplitz_mulVec_sineVector', tridiagonalToeplitz_mulVec_sineVector']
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
      field_simp
      simp only [↓reduceIte]
      ring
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

/-- The grid sines diagonalize the five-point matrix: `A = V D Vᵀ`. -/
private theorem fivePointMatrix_eq (N : ℕ) :
    fivePointMatrix N =
      gridSineMatrix N * diagonal (fivePointEigenvalue N) * (gridSineMatrix N)ᵀ := by
  have hV : gridSineMatrix N * (gridSineMatrix N)ᵀ = 1 :=
    mul_eq_one_comm.1 (transpose_gridSineMatrix_mul N)
  have hAV : fivePointMatrix N * gridSineMatrix N =
      gridSineMatrix N * diagonal (fivePointEigenvalue N) := by
    ext pq jk
    have h := congrFun (fivePointMatrix_mulVec_gridSine N jk).1 pq
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [gridSineMatrix, of_apply]
    rw [h, fivePointEigenvalue, mul_comm]
  rw [← hAV, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- The matrix of grid sines is orthogonal, a unitary element of the real matrices. -/
private theorem gridSineMatrix_mem_unitary (N : ℕ) :
    gridSineMatrix N ∈
      unitary (Matrix (Fin (N - 1) × Fin (N - 1)) (Fin (N - 1) × Fin (N - 1)) ℝ) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact ⟨transpose_gridSineMatrix_mul N, mul_eq_one_comm.1 (transpose_gridSineMatrix_mul N)⟩

/-- Conjugation by the orthogonal matrix of grid sines preserves the spectral norm. -/
private theorem norm_gridSineMatrix_mul_mul (N : ℕ)
    (D : Matrix (Fin (N - 1) × Fin (N - 1)) (Fin (N - 1) × Fin (N - 1)) ℝ) :
    ‖gridSineMatrix N * D * (gridSineMatrix N)ᵀ‖ = ‖D‖ := by
  set U : unitary _ := ⟨gridSineMatrix N, gridSineMatrix_mem_unitary N⟩
  have hU : (gridSineMatrix N)ᵀ = ((star U : unitary _) : Matrix _ _ ℝ) := by
    rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hU, CStarRing.norm_mul_coe_unitary, show gridSineMatrix N = (U : Matrix _ _ ℝ) from rfl,
    CStarRing.norm_coe_unitary_mul]

/-- The sines `sin ((j + 1) π / (2N))` lie between `sin (π / (2N)) > 0` and `cos (π / (2N))`. -/
private theorem sin_mem_Icc {N : ℕ} (j : Fin (N - 1)) :
    0 < sin (π / (2 * N)) ∧ sin (π / (2 * N)) ≤ sin (π * ((j : ℝ) + 1) / (2 * N)) ∧
      sin (π * ((j : ℝ) + 1) / (2 * N)) ≤ cos (π / (2 * N)) := by
  have hN : (2 : ℝ) ≤ N := by
    have := j.isLt
    exact_mod_cast (show 2 ≤ N by omega)
  have hj : (j : ℝ) + 1 ≤ N - 1 := by
    have h := j.isLt
    have : (j : ℕ) + 1 ≤ N - 1 := h
    have h2 : ((N - 1 : ℕ) : ℝ) = N - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h2]
    exact_mod_cast this
  have hpos : 0 < π / (2 * N) := by positivity
  have h1 : π / (2 * N) ≤ π * ((j : ℝ) + 1) / (2 * N) :=
    div_le_div_of_nonneg_right (by nlinarith [pi_pos, (j : ℕ).cast_nonneg (α := ℝ)])
      (by positivity)
  have h2 : π * ((j : ℝ) + 1) / (2 * N) ≤ π / 2 - π / (2 * N) := by
    rw [div_sub_div _ _ two_ne_zero (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have := mul_nonneg (mul_nonneg pi_pos.le (by linarith : (0 : ℝ) ≤ N)) (sub_nonneg.2 hj)
    nlinarith
  refine ⟨sin_pos_of_pos_of_lt_pi hpos (by linarith [pi_pos]),
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) h1, ?_⟩
  rw [← sin_pi_div_two_sub]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) h2

/-- The eigenvalues of the five-point matrix lie between `8h⁻² sin² (π h / 2) > 0` and
`8h⁻² cos² (π h / 2)`. -/
private theorem fivePointEigenvalue_mem_Icc {N : ℕ} (jk : Fin (N - 1) × Fin (N - 1)) :
    0 < 8 * (N : ℝ) ^ 2 * sin (π / (2 * N)) ^ 2 ∧
      8 * (N : ℝ) ^ 2 * sin (π / (2 * N)) ^ 2 ≤ fivePointEigenvalue N jk ∧
      fivePointEigenvalue N jk ≤ 8 * (N : ℝ) ^ 2 * cos (π / (2 * N)) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := sin_mem_Icc jk.1
  obtain ⟨-, h3, h4⟩ := sin_mem_Icc jk.2
  have hN : (0 : ℝ) < N ^ 2 := by
    rw [← cast_sub_one_add_one jk.1]
    positivity
  have ha := pow_le_pow_left₀ h0.le h1 2
  have hb := pow_le_pow_left₀ h0.le h3 2
  have hc := pow_le_pow_left₀ (h0.le.trans h1) h2 2
  have hd := pow_le_pow_left₀ (h0.le.trans h3) h4 2
  refine ⟨by positivity, ?_, ?_⟩ <;> rw [fivePointEigenvalue]
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) hN.le]
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add hc hd) hN.le]

/-- The sup norm of a real vector whose entries are bounded in absolute value by `c`, a bound
attained at some entry, is `c`. -/
private theorem norm_eq_of_forall_abs_le {ι : Type*} [Fintype ι] {d : ι → ℝ} {c : ℝ}
    (h : ∀ i, |d i| ≤ c) (i₀ : ι) (h₀ : d i₀ = c) : ‖d‖ = c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h i₀)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hc).2 fun i ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact h i
  · calc c = ‖d i₀‖ := by rw [h₀, Real.norm_of_nonneg hc]
      _ ≤ ‖d‖ := norm_le_pi_norm d i₀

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
  have hV : V * Vᵀ = 1 := mul_eq_one_comm.1 (transpose_gridSineMatrix_mul N)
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
    rw [hA, norm_gridSineMatrix_mul_mul, l2_opNorm_diagonal]
    refine norm_eq_of_forall_abs_le (fun jk ↦ ?_) (i₁, i₁) hd₁
    rw [abs_of_pos (hpos jk)]
    exact (fivePointEigenvalue_mem_Icc jk).2.2
  have hnorm' : ‖(fivePointMatrix N)⁻¹‖ = 1 / (8 * (N : ℝ) ^ 2 * sin (π / (2 * N)) ^ 2) := by
    rw [hinv, norm_gridSineMatrix_mul_mul, l2_opNorm_diagonal]
    refine norm_eq_of_forall_abs_le (fun jk ↦ ?_) (i₀, i₀) (by rw [Pi.inv_apply, hd₀, one_div])
    rw [Pi.inv_apply, abs_of_pos (inv_pos.2 (hpos jk)), ← one_div]
    exact one_div_le_one_div_of_le (fivePointEigenvalue_mem_Icc jk).1
      (fivePointEigenvalue_mem_Icc jk).2.1
  refine ⟨?_, hnorm, hnorm', ?_⟩
  · have hinj : Function.Injective V.vecMul := fun x y h ↦ by
      simpa [vecMul_vecMul, hV] using congrArg (· ᵥ* Vᵀ) h
    have := (posDef_diagonal_iff.2 hpos).mul_mul_conjTranspose_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, ← hA] at this
  · have hs := (fivePointEigenvalue_mem_Icc (i₀, i₀)).1
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hsin : sin (π / (2 * N)) ≠ 0 := by
      rintro h
      rw [h] at hs
      simp at hs
    rw [conditionNumber_def, ← nonsing_inv_eq_ringInverse, hnorm, hnorm', cot_eq_cos_div_sin]
    field_simp [hsin]

end Norm

end TauCeti
