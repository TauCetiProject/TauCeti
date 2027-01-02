/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Arnoldi.Polynomial
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.ArnoldiReduction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Checks for the Arnoldi process

Worked examples of the Arnoldi vectors `q_j = lanczosVec A b j`, the Arnoldi basis `Q_m`, the
Hessenberg matrices `H_m` and `H⁺_m`, the Arnoldi polynomial and the Hessenberg reduction, over an
arbitrary `RCLike` field. The Arnoldi vectors are identified through their characterization
`Matrix.lanczosVec_eq_of_mem_krylov` rather than by running the Gram–Schmidt process.

* `A = [[0, 1], [0, 0]]`, `b = (0, 1)`: `q₀ = (0, 1)`, `q₁ = (1, 0)`, the grade is `2`,
  `H⁺_1 = (0, 1)ᵀ`, and `H_2 = [[0, 0], [1, 0]]` is nilpotent like `A`. The closed relation
  `A Q_1 = Q_1 H_1` fails, since `K_1(A, b)` is not invariant. The Arnoldi polynomial of degree
  `1` is `X`, and `‖p(A) b‖ ≥ 1` for every monic `p` of degree `1`.
* `A = diag(1, 2, 3, 4)`, `b = (1, 1, 0, 0)`: the grade is `2`, `q₂ = q₃ = 0`, and
  `Q_4ᴴ Q_4 = diag(1, 1, 0, 0)` is not the identity. With `dim K_3(A, b) = 2`, the monic cubics
  `X (X - 1) (X - 2)` and `(X - 1) (X - 2) (X - 5)` both annihilate `b`, so the minimiser of
  `‖p(A) b‖` is not unique without the hypothesis `dim K_m(A, b) = m`.
* `A = [[1, 2, 3], [0, 1, 4], [5, 6, 0]]`, `b = e₀`: the Arnoldi vectors are `e₀, e₂, e₁`, so
  `Q_3` is a permutation matrix, and `H_3 = [[1, 3, 2], [5, 0, 6], [0, 4, 1]]`. The
  characteristic polynomials of `H_1, H_2, H_3` are `X - 1`, `X² - X - 15` and
  `X³ - 2X² - 38X - 1`, and the least values of `‖p(A) e₀‖` over monic `p` of degree `1, 2, 3`
  are `5, 20, 0`. The grade is full, `Qᴴ A Q = H_3` is unreduced Hessenberg, and `U = Q S` with
  `S = diag(1, -1, 1)` is a second unitary Hessenberg reduction with first column `e₀`.
* `A = 1` of order `2`, `U = 1`: `Uᴴ A U` is Hessenberg but not unreduced, matching the grade
  `1` of `e₀`.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lectures 33–34, Theorems 33.1
  and 34.1.
-/

public section

open Matrix Module Polynomial
open scoped ComplexOrder

namespace TauCeti.Examples.Arnoldi

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### A nilpotent matrix -/

/-- The nilpotent matrix `[[0, 1], [0, 0]]`. -/
def nilp : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 1; 0, 0]

private theorem nilp_mulVec (x y : 𝕜) : nilp *ᵥ ![x, y] = ![y, 0] := by
  ext i; fin_cases i <;> simp [nilp, mulVec, dotProduct]

/-- The first Arnoldi vector of `[[0, 1], [0, 0]]` and `(0, 1)` is `(0, 1)`. -/
theorem lanczosVec_nilp_zero : lanczosVec nilp ![(0 : 𝕜), 1] 0 = ![0, 1] := by
  rw [lanczosVec_zero, EuclideanSpace.norm_eq]
  simp

/-- The second Arnoldi vector of `[[0, 1], [0, 0]]` and `(0, 1)` is `(1, 0)`. -/
theorem lanczosVec_nilp_one : lanczosVec nilp ![(0 : 𝕜), 1] 1 = ![1, 0] := by
  have hA : (nilp ^ 1) *ᵥ ![(0 : 𝕜), 1] = ![1, 0] := by rw [pow_one, nilp_mulVec]
  refine lanczosVec_eq_of_mem_krylov (hA ▸ pow_mulVec_mem_krylov (Nat.lt_succ_self 1))
    (fun i hi ↦ ?_) ?_ ?_
  · obtain rfl : i = 0 := by omega
    simp [dotProduct]
  · rw [hA]
    simp [dotProduct]
  · simp [dotProduct]

/-- The grade of `(0, 1)` for `[[0, 1], [0, 0]]` is `2`. -/
theorem finrank_krylov_nilp : finrank 𝕜 (krylov nilp ![(0 : 𝕜), 1] 2) = 2 := by
  have h1 : lanczosVec nilp ![(0 : 𝕜), 1] 1 ≠ 0 := by
    rw [lanczosVec_nilp_one]
    simp
  have h := lanczosVec_ne_zero_iff.1 h1
  have := finrank_krylov_le (nilp : Matrix (Fin 2) (Fin 2) 𝕜) ![0, 1] 2
  rw [Fintype.card_fin] at h
  omega

/-- The extended Hessenberg matrix of `[[0, 1], [0, 0]]` and `(0, 1)` of size `2 × 1`. -/
theorem arnoldiMatrix_nilp_one : arnoldiMatrix nilp ![(0 : 𝕜), 1] 1 = !![0; 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-lanczosVec_zero, lanczosVec_nilp_zero, lanczosVec_nilp_one, nilp_mulVec, dotProduct]

/-- The Hessenberg matrix `H_2` of `[[0, 1], [0, 0]]` and `(0, 1)`. -/
theorem lanczosMatrix_nilp_two : lanczosMatrix nilp ![(0 : 𝕜), 1] 2 = !![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-lanczosVec_zero, lanczosMatrix_apply, lanczosVec_nilp_zero, lanczosVec_nilp_one,
      nilp_mulVec, dotProduct]

/-- `H_2` is nilpotent, like `[[0, 1], [0, 0]]`. -/
theorem lanczosMatrix_nilp_two_sq : lanczosMatrix nilp ![(0 : 𝕜), 1] 2 ^ 2 = 0 := by
  rw [lanczosMatrix_nilp_two, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Without an invariant Krylov space the closed relation `A Q_m = Q_m H_m` fails: for
`[[0, 1], [0, 0]]`, `(0, 1)` and `m = 1`. -/
theorem nilp_mul_arnoldiBasis_one_ne :
    nilp * arnoldiBasis nilp ![(0 : 𝕜), 1] 1 ≠
      arnoldiBasis nilp ![(0 : 𝕜), 1] 1 * lanczosMatrix nilp ![(0 : 𝕜), 1] 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  simp only [arnoldiBasis_apply, Fin.sum_univ_two, Fin.sum_univ_one, lanczosMatrix_apply,
    Fin.isValue, Fin.val_zero, lanczosVec_nilp_zero, nilp_mulVec] at h00
  simp [nilp, dotProduct] at h00

/-- For `[[0, 1], [0, 0]]` and `(0, 1)`, the Arnoldi polynomial of degree `1` is `X`, and every
monic `p` of degree `1` has `‖p(A) b‖ ≥ 1`: for `p = X - c`, `‖(A - c) b‖ = ‖(1, -c)‖`. -/
theorem charpoly_lanczosMatrix_nilp_one :
    (lanczosMatrix nilp ![(0 : 𝕜), 1] 1).charpoly = X ∧
      ∀ p : 𝕜[X], p.Monic → p.natDegree = 1 →
        1 ≤ energyNorm 1 (aeval (nilp : Matrix (Fin 2) (Fin 2) 𝕜) p *ᵥ ![0, 1]) := by
  have hH : lanczosMatrix nilp ![(0 : 𝕜), 1] 1 = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [-lanczosVec_zero, lanczosMatrix_apply, lanczosVec_nilp_zero, nilp_mulVec, dotProduct]
  have hχ : (lanczosMatrix nilp ![(0 : 𝕜), 1] 1).charpoly = X := by
    rw [hH, charpoly_zero, Fintype.card_fin, pow_one]
  refine ⟨hχ, fun p hp hpm ↦ ?_⟩
  have h1 : finrank 𝕜 (krylov nilp ![(0 : 𝕜), 1] 1) = 1 := by
    rw [finrank_krylov, Fintype.card_fin, finrank_krylov_nilp]
    rfl
  have hle := ((charpoly_lanczosMatrix_spec _ _ h1).2 p hp hpm).1
  rw [hχ, aeval_X, nilp_mulVec, energyNorm_one, EuclideanSpace.norm_eq] at hle
  simpa using hle

/-! ### A vector of degenerate grade -/

/-- The diagonal matrix `diag(1, 2, 3, 4)`. -/
def diag4 : Matrix (Fin 4) (Fin 4) 𝕜 := diagonal ![1, 2, 3, 4]

/-- The grade of `(1, 1, 0, 0)` for `diag(1, 2, 3, 4)` is `2`. -/
theorem finrank_krylov_diag4 : finrank 𝕜 (krylov diag4 ![(1 : 𝕜), 1, 0, 0] 4) = 2 := by
  set b : Fin 4 → 𝕜 := ![1, 1, 0, 0]
  have hAb : diag4 *ᵥ b = ![1, 2, 0, 0] := by
    ext i; fin_cases i <;> simp [diag4, b, mulVec_diagonal]
  -- `b` and `A b` are linearly independent, so the grade is at least `2`.
  have hli : LinearIndependent 𝕜 (fun i : Fin 2 ↦ (diag4 ^ (i : ℕ)) *ᵥ b) := by
    have hf : (fun i : Fin 2 ↦ (diag4 ^ (i : ℕ)) *ᵥ b) = ![b, diag4 *ᵥ b] := by
      ext i : 1
      fin_cases i <;> simp
    rw [hf, LinearIndependent.pair_iff, hAb]
    intro s t hst
    have h0 : s + t = 0 := by simpa [b] using congrFun hst 0
    have h1 : s + t * 2 = 0 := by simpa [b] using congrFun hst 1
    exact ⟨by linear_combination 2 * h0 - h1, by linear_combination h1 - h0⟩
  have h2 := (linearIndependent_pow_mulVec_iff diag4 b).1 hli
  -- `A² b = 3 A b - 2 b ∈ K_2`, so the Krylov spaces stop growing at `2`.
  have hA2 : (diag4 ^ 2) *ᵥ b = (3 : 𝕜) • ((diag4 ^ 1) *ᵥ b) - (2 : 𝕜) • ((diag4 ^ 0) *ᵥ b) := by
    ext i; fin_cases i <;> simp [diag4, b, diagonal_pow, mulVec_diagonal] <;> norm_num
  have hK : krylov diag4 b (2 + 1) = krylov diag4 b 2 := by
    rw [krylov_succ_eq_iff, hA2]
    exact sub_mem (Submodule.smul_mem _ _ (pow_mulVec_mem_krylov (by norm_num)))
      (Submodule.smul_mem _ _ (pow_mulVec_mem_krylov (by norm_num)))
  have h3 := krylov_succ_eq_iff_finrank_le.1 hK
  rw [Fintype.card_fin] at h2 h3
  omega

/-- The Arnoldi vectors of `diag(1, 2, 3, 4)` and `(1, 1, 0, 0)` vanish from the grade `2` on. -/
theorem lanczosVec_diag4_eq_zero {j : ℕ} (hj : 2 ≤ j) :
    lanczosVec diag4 ![(1 : 𝕜), 1, 0, 0] j = 0 :=
  lanczosVec_eq_zero_iff.2 (by rwa [Fintype.card_fin, finrank_krylov_diag4])

/-- For `diag(1, 2, 3, 4)` and `(1, 1, 0, 0)`, `Q_4ᴴ Q_4 = diag(1, 1, 0, 0)` is not the identity:
orthonormality of the Arnoldi basis needs `dim K_m(A, b) = m`. -/
theorem conjTranspose_arnoldiBasis_diag4_mul_self :
    (arnoldiBasis diag4 ![(1 : 𝕜), 1, 0, 0] 4)ᴴ * arnoldiBasis diag4 ![(1 : 𝕜), 1, 0, 0] 4 =
      diagonal ![1, 1, 0, 0] := by
  set b : Fin 4 → 𝕜 := ![1, 1, 0, 0]
  ext i j
  have h : ((arnoldiBasis diag4 b 4)ᴴ * arnoldiBasis diag4 b 4) i j =
      star (lanczosVec diag4 b i) ⬝ᵥ lanczosVec diag4 b j := by
    simp [Matrix.mul_apply, dotProduct]
  rw [h]
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonal_apply_eq]
    by_cases hi : (i : ℕ) < 2
    · have hne : lanczosVec diag4 b i ≠ 0 :=
        lanczosVec_ne_zero_iff.2 (by rwa [Fintype.card_fin, finrank_krylov_diag4])
      rw [star_lanczosVec_dotProduct_self hne]
      fin_cases i <;> simp [b] at hi ⊢
    · rw [lanczosVec_diag4_eq_zero (not_lt.1 hi), dotProduct_zero]
      fin_cases i <;> simp [b] at hi ⊢
  · rw [star_lanczosVec_dotProduct_lanczosVec_of_ne (Fin.val_injective.ne hij),
      diagonal_apply_ne _ hij]

/-- For `diag(1, 2, 3, 4)` and `(1, 1, 0, 0)`, where `dim K_3(A, b) = 2 < 3`, the monic cubic
minimising `‖p(A) b‖` is not unique: `X (X - 1) (X - 2)` and `(X - 1) (X - 2) (X - 5)` both
annihilate `b`. -/
theorem aeval_diag4_mulVec_eq_zero :
    finrank 𝕜 (krylov diag4 ![(1 : 𝕜), 1, 0, 0] 3) = 2 ∧
      aeval (diag4 : Matrix (Fin 4) (Fin 4) 𝕜) (X * (X - 1) * (X - 2) : 𝕜[X]) *ᵥ
        ![1, 1, 0, 0] = 0 ∧
      aeval (diag4 : Matrix (Fin 4) (Fin 4) 𝕜) ((X - 1) * (X - 2) * (X - 5) : 𝕜[X]) *ᵥ
        ![1, 1, 0, 0] = 0 ∧
      (X * (X - 1) * (X - 2) : 𝕜[X]) ≠ (X - 1) * (X - 2) * (X - 5) := by
  refine ⟨?_, ?_, ?_, fun h ↦ ?_⟩
  · rw [finrank_krylov, Fintype.card_fin, finrank_krylov_diag4]
    rfl
  · rw [diag4, aeval_diagonal]
    ext i; fin_cases i <;> simp [mulVec_diagonal]
  · rw [diag4, aeval_diagonal]
    ext i; fin_cases i <;> norm_num [mulVec_diagonal]
  · have h0 := congrArg (eval 0) h
    norm_num at h0

/-! ### A `3 × 3` matrix of full grade -/

/-- The matrix `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]`. -/
def mat3 : Matrix (Fin 3) (Fin 3) 𝕜 := !![1, 2, 3; 0, 1, 4; 5, 6, 0]

private theorem mat3_mulVec (x y z : 𝕜) :
    mat3 *ᵥ ![x, y, z] = ![x + 2 * y + 3 * z, y + 4 * z, 5 * x + 6 * y] := by
  ext i; fin_cases i <;> simp [mat3, mulVec, dotProduct, Fin.sum_univ_three]

private theorem mat3_pow_one_mulVec : (mat3 ^ 1) *ᵥ ![(1 : 𝕜), 0, 0] = ![1, 0, 5] := by
  rw [pow_one, mat3_mulVec]
  norm_num

private theorem mat3_pow_two_mulVec : (mat3 ^ 2) *ᵥ ![(1 : 𝕜), 0, 0] = ![16, 20, 5] := by
  rw [sq, ← mulVec_mulVec, ← pow_one mat3, mat3_pow_one_mulVec, pow_one, mat3_mulVec]
  norm_num

private theorem mat3_pow_three_mulVec : (mat3 ^ 3) *ᵥ ![(1 : 𝕜), 0, 0] = ![71, 40, 200] := by
  rw [pow_succ', ← mulVec_mulVec, mat3_pow_two_mulVec, mat3_mulVec]
  norm_num

/-- The first Arnoldi vector of `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` and `e₀` is `e₀`. -/
theorem lanczosVec_mat3_zero : lanczosVec mat3 ![(1 : 𝕜), 0, 0] 0 = ![1, 0, 0] := by
  rw [lanczosVec_zero, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- The second Arnoldi vector of `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` and `e₀` is `e₂`. -/
theorem lanczosVec_mat3_one : lanczosVec mat3 ![(1 : 𝕜), 0, 0] 1 = ![0, 0, 1] := by
  have hv : ![(0 : 𝕜), 0, 1] =
      (5 : 𝕜)⁻¹ • ((mat3 ^ 1) *ᵥ ![1, 0, 0] - (mat3 ^ 0) *ᵥ ![1, 0, 0]) := by
    rw [mat3_pow_one_mulVec, pow_zero, one_mulVec]
    ext i; fin_cases i <;> simp
  refine lanczosVec_eq_of_mem_krylov ?_ (fun i hi ↦ ?_) ?_ ?_
  · rw [hv]
    exact Submodule.smul_mem _ _
      (sub_mem (pow_mulVec_mem_krylov (by norm_num)) (pow_mulVec_mem_krylov (by norm_num)))
  · obtain rfl : i = 0 := by omega
    simp [dotProduct, Fin.sum_univ_three]
  · rw [mat3_pow_one_mulVec]
    simp [dotProduct, Fin.sum_univ_three, RCLike.conj_ofNat]
  · simp [dotProduct, Fin.sum_univ_three]

/-- The third Arnoldi vector of `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` and `e₀` is `e₁`. -/
theorem lanczosVec_mat3_two : lanczosVec mat3 ![(1 : 𝕜), 0, 0] 2 = ![0, 1, 0] := by
  have hv : ![(0 : 𝕜), 1, 0] = (20 : 𝕜)⁻¹ • ((mat3 ^ 2) *ᵥ ![1, 0, 0] -
      (mat3 ^ 1) *ᵥ ![1, 0, 0] - (15 : 𝕜) • (mat3 ^ 0) *ᵥ ![1, 0, 0]) := by
    rw [mat3_pow_two_mulVec, mat3_pow_one_mulVec, pow_zero, one_mulVec]
    ext i; fin_cases i <;> norm_num
  refine lanczosVec_eq_of_mem_krylov ?_ (fun i hi ↦ ?_) ?_ ?_
  · rw [hv]
    exact Submodule.smul_mem _ _ (sub_mem (sub_mem (pow_mulVec_mem_krylov (by norm_num))
      (pow_mulVec_mem_krylov (by norm_num))) (Submodule.smul_mem _ _
        (pow_mulVec_mem_krylov (by norm_num))))
  · interval_cases i
    · simp [dotProduct, Fin.sum_univ_three]
    · rw [mat3_pow_one_mulVec]
      simp [dotProduct, Fin.sum_univ_three]
  · rw [mat3_pow_two_mulVec]
    simp [dotProduct, Fin.sum_univ_three, RCLike.conj_ofNat]
  · simp [dotProduct, Fin.sum_univ_three]

/-- The grade of `e₀` for `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` is the full order `3`. -/
theorem finrank_krylov_mat3 : finrank 𝕜 (krylov mat3 ![(1 : 𝕜), 0, 0] 3) = 3 := by
  have h2 : lanczosVec mat3 ![(1 : 𝕜), 0, 0] 2 ≠ 0 := by
    rw [lanczosVec_mat3_two]
    simp
  have h := lanczosVec_ne_zero_iff.1 h2
  have := finrank_krylov_le (mat3 : Matrix (Fin 3) (Fin 3) 𝕜) ![1, 0, 0] 3
  rw [Fintype.card_fin] at h
  omega

/-- The Arnoldi basis `Q_3` of `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` and `e₀` is the permutation
matrix with columns `e₀, e₂, e₁`. -/
theorem arnoldiBasis_mat3 :
    arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3 = !![1, 0, 0; 0, 0, 1; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-lanczosVec_zero, lanczosVec_mat3_zero, lanczosVec_mat3_one, lanczosVec_mat3_two]

/-- The Hessenberg matrix `H_3` of `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` and `e₀`, with
subdiagonal `5, 4`. -/
theorem lanczosMatrix_mat3_three :
    lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] 3 = !![1, 3, 2; 5, 0, 6; 0, 4, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-lanczosVec_zero, lanczosMatrix_apply, lanczosVec_mat3_zero, lanczosVec_mat3_one,
      lanczosVec_mat3_two, mat3_mulVec, dotProduct, Fin.sum_univ_three]

/-- The Hessenberg matrix `H_2` of `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` and `e₀`. -/
theorem lanczosMatrix_mat3_two : lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] 2 = !![1, 3; 5, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-lanczosVec_zero, lanczosMatrix_apply, lanczosVec_mat3_zero, lanczosVec_mat3_one,
      mat3_mulVec, dotProduct, Fin.sum_univ_three]

/-- The Hessenberg matrix `H_1` of `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` and `e₀`. -/
theorem lanczosMatrix_mat3_one : lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [-lanczosVec_zero, lanczosMatrix_apply, lanczosVec_mat3_zero, mat3_mulVec, dotProduct,
    Fin.sum_univ_three]

/-- The characteristic polynomials of `H_1`, `H_2` and `H_3` for `[[1, 2, 3], [0, 1, 4],
[5, 6, 0]]` and `e₀`. -/
theorem charpoly_lanczosMatrix_mat3 :
    (lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] 1).charpoly = X - 1 ∧
      (lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] 2).charpoly = X ^ 2 - X - 15 ∧
      (lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] 3).charpoly = X ^ 3 - 2 * X ^ 2 - 38 * X - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lanczosMatrix_mat3_one, charpoly_one, Fintype.card_fin, pow_one]
  · rw [lanczosMatrix_mat3_two, charpoly_fin_two, trace_fin_two, det_fin_two]
    simp [C_ofNat]
    ring
  · rw [lanczosMatrix_mat3_three, charpoly, det_fin_three]
    simp [C_ofNat]
    ring

/-- The vectors `χ_m(A) e₀` for the characteristic polynomials `χ_m` of `H_1`, `H_2` and `H_3` of
`[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` and `e₀`: `(0, 0, 5)`, `(0, 20, 0)` and `0`. -/
theorem aeval_charpoly_lanczosMatrix_mat3_mulVec :
    aeval (mat3 (𝕜 := 𝕜)) (lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] 1).charpoly *ᵥ ![1, 0, 0] =
        ![0, 0, 5] ∧
      aeval (mat3 (𝕜 := 𝕜)) (lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] 2).charpoly *ᵥ ![1, 0, 0] =
        ![0, 20, 0] ∧
      aeval (mat3 (𝕜 := 𝕜)) (lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] 3).charpoly *ᵥ ![1, 0, 0] =
        0 := by
  obtain ⟨h1, h2, h3⟩ := charpoly_lanczosMatrix_mat3 (𝕜 := 𝕜)
  rw [h1, h2, h3]
  simp only [map_sub, map_mul, map_one, map_ofNat, aeval_X, aeval_X_pow, sub_mulVec,
    ← mulVec_mulVec, ofNat_mulVec, one_mulVec, mat3_pow_two_mulVec, mat3_pow_three_mulVec]
  refine ⟨?_, ?_, ?_⟩ <;> · ext i; fin_cases i <;> norm_num [mat3_mulVec]

/-- Up to the full grade `3`, the least residual `‖p(A) e₀‖` over monic `p` of degree `m` is
attained by the characteristic polynomial of `H_m`. -/
private theorem isLeast_energyNorm_aeval_mat3_mulVec_of_le {m : ℕ} (hm : m ≤ 3) {r : ℝ}
    (hr : energyNorm 1 (aeval (mat3 (𝕜 := 𝕜)) (lanczosMatrix mat3 ![(1 : 𝕜), 0, 0] m).charpoly *ᵥ
      ![1, 0, 0]) = r) :
    IsLeast {s | ∃ p : 𝕜[X], p.Monic ∧ p.natDegree = m ∧
      s = energyNorm 1 (aeval (mat3 (𝕜 := 𝕜)) p *ᵥ ![1, 0, 0])} r := by
  have hK : finrank 𝕜 (krylov mat3 ![(1 : 𝕜), 0, 0] m) = m := by
    rw [finrank_krylov, Fintype.card_fin, finrank_krylov_mat3]
    exact min_eq_left hm
  refine ⟨⟨_, charpoly_monic _, (charpoly_natDegree_eq_dim _).trans (Fintype.card_fin m),
    hr.symm⟩, ?_⟩
  rintro _ ⟨p, hp, hpm, rfl⟩
  exact hr ▸ ((charpoly_lanczosMatrix_spec _ _ hK).2 p hp hpm).1

/-- For `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` and `e₀`, the least values of `‖p(A) e₀‖` over monic
polynomials `p` of degree `1`, `2` and `3` are `5`, `20` and `0`. -/
theorem isLeast_energyNorm_aeval_mat3_mulVec :
    IsLeast {s | ∃ p : 𝕜[X], p.Monic ∧ p.natDegree = 1 ∧
        s = energyNorm 1 (aeval (mat3 (𝕜 := 𝕜)) p *ᵥ ![1, 0, 0])} 5 ∧
      IsLeast {s | ∃ p : 𝕜[X], p.Monic ∧ p.natDegree = 2 ∧
        s = energyNorm 1 (aeval (mat3 (𝕜 := 𝕜)) p *ᵥ ![1, 0, 0])} 20 ∧
      IsLeast {s | ∃ p : 𝕜[X], p.Monic ∧ p.natDegree = 3 ∧
        s = energyNorm 1 (aeval (mat3 (𝕜 := 𝕜)) p *ᵥ ![1, 0, 0])} 0 := by
  obtain ⟨h1, h2, h3⟩ := aeval_charpoly_lanczosMatrix_mat3_mulVec (𝕜 := 𝕜)
  refine ⟨isLeast_energyNorm_aeval_mat3_mulVec_of_le (by norm_num) ?_,
    isLeast_energyNorm_aeval_mat3_mulVec_of_le (by norm_num) ?_,
    isLeast_energyNorm_aeval_mat3_mulVec_of_le le_rfl (by rw [h3, energyNorm_zero])⟩
  · rw [h1, energyNorm_one, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  · rw [h2, energyNorm_one, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]

/-- `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` has full grade at `e₀`, so its Arnoldi basis `Q` is
unitary and reduces it to the unreduced Hessenberg matrix `Qᴴ A Q = H_3`, with subdiagonal
`5, 4`. -/
theorem arnoldiBasis_mat3_isUnreducedHessenberg :
    arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3 ∈ unitary (Matrix (Fin 3) (Fin 3) 𝕜) ∧
      (arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3)ᴴ * mat3 * arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3 =
        !![1, 3, 2; 5, 0, 6; 0, 4, 1] ∧
      (!![1, 3, 2; 5, 0, 6; 0, 4, 1] : Matrix (Fin 3) (Fin 3) 𝕜).IsUnreducedHessenberg := by
  obtain ⟨hQ, -, hQH, hH⟩ :=
    arnoldiBasis_isUnreducedHessenberg mat3 ![(1 : 𝕜), 0, 0] finrank_krylov_mat3
  rw [lanczosMatrix_mat3_three] at hQH hH
  exact ⟨hQ, hQH, hH⟩

/-- A second unitary Hessenberg reduction of `[[1, 2, 3], [0, 1, 4], [5, 6, 0]]` with first
column `e₀`: `U = Q S` for the phase matrix `S = diag(1, -1, 1)`, and `Uᴴ A U = S H_3 S` is
again unreduced. Hessenberg reductions with a given first column are unique only up to phases. -/
theorem arnoldiBasis_mat3_mul_phase_isUnreducedHessenberg :
    arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3 * diagonal ![1, -1, 1] ∈
        unitary (Matrix (Fin 3) (Fin 3) 𝕜) ∧
      (∀ i, (arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3 * diagonal ![(1 : 𝕜), -1, 1] :
        Matrix (Fin 3) (Fin 3) 𝕜) i 0 = ![1, 0, 0] i) ∧
      (arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3 * diagonal ![1, -1, 1])ᴴ * mat3 *
          (arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3 * diagonal ![1, -1, 1]) =
        !![1, -3, 2; -5, 0, -6; 0, -4, 1] ∧
      (!![1, -3, 2; -5, 0, -6; 0, -4, 1] : Matrix (Fin 3) (Fin 3) 𝕜).IsUnreducedHessenberg := by
  obtain ⟨hQ, hQH, -⟩ := arnoldiBasis_mat3_isUnreducedHessenberg (𝕜 := 𝕜)
  have hS : diagonal ![(1 : 𝕜), -1, 1] ∈ unitary (Matrix (Fin 3) (Fin 3) 𝕜) := by
    refine diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 fun i ↦ ?_)
    fin_cases i <;> simp [Unitary.mem_iff]
  refine ⟨mul_mem hQ hS, fun i ↦ ?_, ?_, ?_⟩
  · rw [arnoldiBasis_mat3]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · have h : (arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3 * diagonal ![1, -1, 1])ᴴ * mat3 *
        (arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3 * diagonal ![1, -1, 1]) =
        (diagonal ![1, -1, 1])ᴴ * ((arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3)ᴴ * mat3 *
          arnoldiBasis mat3 ![(1 : 𝕜), 0, 0] 3) * diagonal ![1, -1, 1] := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [h, hQH]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [isUnreducedHessenberg_fin_iff]
    refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp_all

/-- A negative control for the characterization of full grade: for the identity matrix `A` of
order `2` and `U = 1`, the matrix `Uᴴ A U = 1` is upper Hessenberg but not unreduced, and the grade
of `e₀` is `1`, not `2`. -/
theorem not_isUnreducedHessenberg_one :
    (1 : Matrix (Fin 2) (Fin 2) 𝕜).IsUpperHessenberg ∧
      ¬(1 : Matrix (Fin 2) (Fin 2) 𝕜).IsUnreducedHessenberg ∧
      finrank 𝕜 (krylov (1 : Matrix (Fin 2) (Fin 2) 𝕜) ![1, 0] 2) = 1 := by
  refine ⟨isUpperHessenberg_fin_iff.2 fun i j h ↦ ?_, fun h ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at h
  · have := (isUnreducedHessenberg_fin_iff.1 h).2 1 0 rfl
    simp at this
  · have hK : krylov (1 : Matrix (Fin 2) (Fin 2) 𝕜) ![1, 0] (1 + 1) =
        krylov (1 : Matrix (Fin 2) (Fin 2) 𝕜) ![1, 0] 1 := by
      rw [krylov_succ_eq_iff, one_pow, one_mulVec]
      exact self_mem_krylov one_pos
    rw [hK, krylov_one, finrank_span_singleton]
    simp

end TauCeti.Examples.Arnoldi
