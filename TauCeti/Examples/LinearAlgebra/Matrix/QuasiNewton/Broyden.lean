/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Broyden
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Broyden's class with exact line searches on two quadratics

We follow `Matrix.quadraticSeq`, the quasi-Newton method with exact line searches and an update
from Broyden's class, on two quadratics `xᵀ A x / 2 - bᵀ x` in the plane, from `x₀ = 0` and
`H₀ = 1`.

* *Termination in two steps.* For `A = diag(1, 2)` and `b = (1, 1)`, whatever the parameters `φ k`,
  the first step reaches `x₁ = (2/3, 2/3)` and the matrix
  `H₁ = (1/45) [[51 + 4 φ₀, -3 - 2 φ₀], [-3 - 2 φ₀, 24 + φ₀]]`, which is
  `[[17/15, -1/15], [-1/15, 8/15]]` for DFP (`φ₀ = 0`) and `[[11/9, -1/9], [-1/9, 5/9]]` for BFGS
  (`φ₀ = 1`). Its determinant is `(φ₀ + 9) / 15`, and it is positive definite exactly when
  `-9 < φ₀`. For every `φ₀ ≠ -9` and every `φ₁`, the second step reaches the minimizer
  `x₂ = A⁻¹ b = (1, 1/2)` with `H₂ = A⁻¹ = diag(1, 1/2)`, as Broyden's quadratic termination theorem
  predicts for `φ₀, φ₁ ≥ 0`.
* *A negative parameter.* For `φ₀ = -9` the matrix `H₁ = [[1/3, 1/3], [1/3, 1/3]]` is singular
  and annihilates the gradient `g₁ = (-1/3, 1/3)`, so every later step is `0`: the sequence stays at
  `x₁ ≠ A⁻¹ b` forever. Termination therefore needs a lower bound on the parameters.
* *Early termination.* For `A = diag(1, 3)` and `b = (1, 0)`, the gradient `g₀ = (-1, 0)` is an
  eigenvector of `A`, and for every choice of parameters the first step reaches `A⁻¹ b = (1, 0)`
  with `H₁ = 1`; the sequence then stays at `(A⁻¹ b, 1)`, and `1 ≠ A⁻¹`. So the conclusion
  `H_n = A⁻¹` of quadratic termination needs the iterates before step `n` to miss the minimizer.

## References

* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Review 19
  (1977), 46-89: the exact step (8.4), Broyden's class (8.6) and Theorem 8.1.
-/

public section

open Matrix

namespace TauCeti.Examples.BroydenClass

/-! ### Termination in two steps on `diag(1, 2)` -/

/-- The inverse of `diag(1, 2)` is `diag(1, 1/2)`. -/
theorem inv_diagonal_one_two : (diagonal ![(1 : ℝ), 2])⁻¹ = diagonal ![1, 1 / 2] := by
  rw [inv_diagonal_of_ne_zero (by simp [Fin.forall_fin_two])]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The minimizer of `xᵀ diag(1, 2) x / 2 - (1, 1)ᵀ x` is `(1, 1/2)`. -/
theorem inv_diagonal_one_two_mulVec : (diagonal ![(1 : ℝ), 2])⁻¹ *ᵥ ![1, 1] = ![1, 1 / 2] := by
  rw [inv_diagonal_one_two]
  ext i
  fin_cases i <;> simp [mulVec_diagonal]

/-- The first step on `xᵀ diag(1, 2) x / 2 - (1, 1)ᵀ x` from `x₀ = 0` with `H₀ = 1` reaches
`(2/3, 2/3)` with the matrix `(1/45) [[51 + 4 φ₀, -3 - 2 φ₀], [-3 - 2 φ₀, 24 + φ₀]]`, for every
parameter `φ₀`. -/
theorem quadraticSeq_one_eq (φ : ℕ → ℝ) :
    quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1 =
      (![2 / 3, 2 / 3],
        (1 / 45 : ℝ) • !![51 + 4 * φ 0, -3 - 2 * φ 0; -3 - 2 * φ 0, 24 + φ 0]) := by
  rw [quadraticSeq_succ, quadraticSeq_zero,
    quadraticStep_def _ _ _ _ (g := ![-1, -1]) (d := ![-1, -1]) (s := ![2 / 3, 2 / 3])
      (by ext i; fin_cases i <;> simp) (by simp)
      (by ext i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two, mulVec_diagonal])]
  have hy : diagonal ![(1 : ℝ), 2] *ᵥ ![2 / 3, 2 / 3] = ![2 / 3, 4 / 3] := by
    ext i; fin_cases i <;> norm_num [mulVec_diagonal]
  refine Prod.ext (by ext i; fin_cases i <;> simp) ?_
  rw [hy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [broydenInvUpdate_def, dfpInvUpdate_def, bfgsInvUpdate_def, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply, vecMulVec_apply] <;> ring

/-- For DFP (`φ₀ = 0`), the first matrix is `[[17/15, -1/15], [-1/15, 8/15]]`. -/
theorem quadraticSeq_one_snd_of_eq_zero {φ : ℕ → ℝ} (hφ : φ 0 = 0) :
    (quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1).2 =
      !![17 / 15, -1 / 15; -1 / 15, 8 / 15] := by
  rw [quadraticSeq_one_eq, hφ]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- For BFGS (`φ₀ = 1`), the first matrix is `[[11/9, -1/9], [-1/9, 5/9]]`. -/
theorem quadraticSeq_one_snd_of_eq_one {φ : ℕ → ℝ} (hφ : φ 0 = 1) :
    (quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1).2 =
      !![11 / 9, -1 / 9; -1 / 9, 5 / 9] := by
  rw [quadraticSeq_one_eq, hφ]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The determinant of the first matrix is `(φ₀ + 9) / 15`. -/
theorem det_quadraticSeq_one_snd (φ : ℕ → ℝ) :
    (quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1).2.det = (φ 0 + 9) / 15 := by
  rw [quadraticSeq_one_eq, det_smul, det_fin_two_of]
  norm_num
  ring

/-- The first matrix is positive definite exactly when `-9 < φ₀`. Its quadratic form is
`(x₀ + x₁)² / 3 + (φ₀ + 9) (2 x₀ - x₁)² / 45`. -/
theorem posDef_quadraticSeq_one_snd_iff (φ : ℕ → ℝ) :
    (quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1).2.PosDef ↔ -9 < φ 0 := by
  have hform (x : Fin 2 → ℝ) :
      star x ⬝ᵥ ((quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1).2 *ᵥ x) =
        (x 0 + x 1) ^ 2 / 3 + (φ 0 + 9) * (2 * x 0 - x 1) ^ 2 / 45 := by
    rw [quadraticSeq_one_eq]
    simp [dotProduct, Fin.sum_univ_two, mulVec, smul_eq_mul]
    ring
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩
    have := h (x := ![1, -1]) fun h ↦ by simpa using congr_fun h 0
    rw [hform] at this
    norm_num at this
    linarith
  · intro hφ
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [quadraticSeq_one_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hform]
    rcases eq_or_ne (x 0 + x 1) 0 with h | h
    · have h2 : 2 * x 0 - x 1 ≠ 0 := fun h2 ↦ hx <| by
        ext i; fin_cases i <;> simp <;> linarith
      have : 0 < φ 0 + 9 := by linarith
      rw [h]
      positivity
    · have : 0 ≤ φ 0 + 9 := by linarith
      positivity

/-- The DFP inverse update of the first matrix along the second step `s₁ = (1/3, -1/6)`, with
gradient change `y₁ = (1/3, -1/3)`, is `diag(1, 1/2)` when `φ₀ ≠ -9`. -/
private theorem dfpInvUpdate_second {φ₀ : ℝ} (hφ : φ₀ ≠ -9) :
    dfpInvUpdate ((1 / 45 : ℝ) • !![51 + 4 * φ₀, -3 - 2 * φ₀; -3 - 2 * φ₀, 24 + φ₀])
      ![1 / 3, -1 / 6] ![1 / 3, -1 / 3] = diagonal ![1, 1 / 2] := by
  have hc : (φ₀ + 9) / 45 ≠ 0 := div_ne_zero (fun h ↦ hφ (by linarith)) (by norm_num)
  have hHy : ((1 / 45 : ℝ) • !![51 + 4 * φ₀, -3 - 2 * φ₀; -3 - 2 * φ₀, 24 + φ₀]) *ᵥ
      ![1 / 3, -1 / 3] = ((φ₀ + 9) / 45) • ![2, -1] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hyH : ![1 / 3, -1 / 3] ᵥ* ((1 / 45 : ℝ) •
      !![51 + 4 * φ₀, -3 - 2 * φ₀; -3 - 2 * φ₀, 24 + φ₀]) = ((φ₀ + 9) / 45) • ![2, -1] := by
    ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  have hyHy : ![(1 : ℝ) / 3, -1 / 3] ⬝ᵥ (((φ₀ + 9) / 45) • ![2, -1]) = (φ₀ + 9) / 45 := by
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hsy : ![(1 : ℝ) / 3, -1 / 6] ⬝ᵥ ![1 / 3, -1 / 3] = 1 / 6 := by
    norm_num [dotProduct, Fin.sum_univ_two]
  have hww : vecMulVec ![(2 : ℝ), -1] ![2, -1] = !![4, -2; -2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply]
  have hss : vecMulVec ![(1 : ℝ) / 3, -1 / 6] ![1 / 3, -1 / 6] =
      !![1 / 9, -1 / 18; -1 / 18, 1 / 36] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply]
  rw [dfpInvUpdate_def, hHy, hyH, hyHy, hsy, smul_vecMulVec, vecMulVec_smul,
    inv_smul_smul₀ hc, hww, hss]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

/-- The BFGS inverse update of the first matrix along the second step `s₁ = (1/3, -1/6)`, with
gradient change `y₁ = (1/3, -1/3)`, is `diag(1, 1/2)` for every `φ₀`. -/
private theorem bfgsInvUpdate_second (φ₀ : ℝ) :
    bfgsInvUpdate ((1 / 45 : ℝ) • !![51 + 4 * φ₀, -3 - 2 * φ₀; -3 - 2 * φ₀, 24 + φ₀])
      ![1 / 3, -1 / 6] ![1 / 3, -1 / 3] = diagonal ![1, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bfgsInvUpdate_def, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.one_apply, vecMulVec_apply] <;> ring

/-- **Termination in two steps.** On `xᵀ diag(1, 2) x / 2 - (1, 1)ᵀ x` from `x₀ = 0` with `H₀ = 1`,
for every `φ₀ ≠ -9` and every `φ₁`, the second step reaches the minimizer `A⁻¹ b` with the matrix
`A⁻¹`. -/
theorem quadraticSeq_two_eq {φ : ℕ → ℝ} (hφ : φ 0 ≠ -9) :
    quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 2 =
      ((diagonal ![(1 : ℝ), 2])⁻¹ *ᵥ ![1, 1], (diagonal ![(1 : ℝ), 2])⁻¹) := by
  have hc : φ 0 + 9 ≠ 0 := fun h ↦ hφ (by linarith)
  rw [quadraticSeq_succ, quadraticSeq_one_eq,
    quadraticStep_def _ _ _ _ (g := ![-1 / 3, 1 / 3]) (d := ((φ 0 + 9) / 45) • ![-2, 1])
      (s := ![1 / 3, -1 / 6])
      (by ext i; fin_cases i <;> norm_num [mulVec_diagonal])
      (by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
      (by
        ext i
        fin_cases i
        · simp [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
          field_simp
        · simp [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
          field_simp
          norm_num),
    inv_diagonal_one_two_mulVec, inv_diagonal_one_two]
  have hy : diagonal ![(1 : ℝ), 2] *ᵥ ![1 / 3, -1 / 6] = ![1 / 3, -1 / 3] := by
    ext i; fin_cases i <;> norm_num [mulVec_diagonal]
  refine Prod.ext (by ext i; fin_cases i <;> norm_num) ?_
  rw [hy, broydenInvUpdate_def, dfpInvUpdate_second hφ, bfgsInvUpdate_second]
  exact Convex.combo_self (sub_add_cancel 1 (φ 1)) _

/-! ### A negative parameter -/

/-- For `φ₀ = -9`, the first matrix `[[1/3, 1/3], [1/3, 1/3]]` annihilates the gradient
`(-1/3, 1/3)` at `x₁ = (2/3, 2/3)`, and the sequence stays at `(x₁, H₁)` from step `1` on. -/
theorem quadraticSeq_eq_of_eq_neg_nine {φ : ℕ → ℝ} (hφ : φ 0 = -9) {k : ℕ} (hk : 1 ≤ k) :
    quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 k =
      (![2 / 3, 2 / 3], !![1 / 3, 1 / 3; 1 / 3, 1 / 3]) := by
  have h₁ : quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1 =
      (![2 / 3, 2 / 3], !![1 / 3, 1 / 3; 1 / 3, 1 / 3]) := by
    rw [quadraticSeq_one_eq, hφ]
    refine Prod.ext rfl ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  induction k, hk using Nat.le_induction with
  | base => exact h₁
  | succ k _ ih =>
    rw [quadraticSeq_succ, ih]
    refine quadraticStep_eq_self_of_mulVec_eq_zero _ ?_
    ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- **Termination needs a lower bound on the parameters.** For `φ₀ = -9`, no iterate reaches the
minimizer `A⁻¹ b` of `xᵀ diag(1, 2) x / 2 - (1, 1)ᵀ x`. -/
theorem quadraticSeq_fst_ne_of_eq_neg_nine {φ : ℕ → ℝ} (hφ : φ 0 = -9) (k : ℕ) :
    (quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 k).1 ≠
      (diagonal ![(1 : ℝ), 2])⁻¹ *ᵥ ![1, 1] := by
  rw [inv_diagonal_one_two_mulVec]
  intro h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using congr_fun h 0
  · rw [quadraticSeq_eq_of_eq_neg_nine hφ hk] at h
    norm_num at h

/-! ### Early termination on `diag(1, 3)` -/

/-- The inverse of `diag(1, 3)` is `diag(1, 1/3)`. -/
theorem inv_diagonal_one_three : (diagonal ![(1 : ℝ), 3])⁻¹ = diagonal ![1, 1 / 3] := by
  rw [inv_diagonal_of_ne_zero (by simp [Fin.forall_fin_two])]
  congr 1
  ext i
  fin_cases i <;> simp

/-- On `xᵀ diag(1, 3) x / 2 - (1, 0)ᵀ x` from `x₀ = 0` with `H₀ = 1`, for every choice of
parameters, the first step reaches the minimizer `A⁻¹ b = (1, 0)` with the matrix `1`, and the
sequence stays there. -/
theorem quadraticSeq_diagonal_one_three {φ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    quadraticSeq (diagonal ![1, 3]) ![1, 0] φ 0 1 k =
      ((diagonal ![(1 : ℝ), 3])⁻¹ *ᵥ ![1, 0], 1) := by
  have hmin : (diagonal ![(1 : ℝ), 3])⁻¹ *ᵥ ![1, 0] = ![1, 0] := by
    rw [inv_diagonal_one_three]
    ext i
    fin_cases i <;> simp [mulVec_diagonal]
  have hy : diagonal ![(1 : ℝ), 3] *ᵥ ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [mulVec_diagonal]
  rw [hmin]
  induction k, hk using Nat.le_induction with
  | base =>
    rw [quadraticSeq_succ, quadraticSeq_zero,
      quadraticStep_def _ _ _ _ (g := ![-1, 0]) (d := ![-1, 0]) (s := ![1, 0])
        (by ext i; fin_cases i <;> simp) (by simp)
        (by ext i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two, mulVec_diagonal])]
    refine Prod.ext (by ext i; fin_cases i <;> simp) ?_
    rw [hy]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [broydenInvUpdate_def, dfpInvUpdate_def, bfgsInvUpdate_def, dotProduct,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply, vecMulVec_apply]
  | succ k _ ih =>
    rw [quadraticSeq_succ, ih]
    refine quadraticStep_eq_self_of_mulVec_eq_zero _ ?_
    simp [hy]

/-- **Quadratic termination needs the earlier iterates to miss the minimizer.** On
`xᵀ diag(1, 3) x / 2 - (1, 0)ᵀ x` from `x₀ = 0` with `H₀ = 1`, every matrix after the first step is
`1`, which is not `A⁻¹`. -/
theorem quadraticSeq_snd_ne_inv_diagonal_one_three {φ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (quadraticSeq (diagonal ![1, 3]) ![1, 0] φ 0 1 k).2 ≠ (diagonal ![(1 : ℝ), 3])⁻¹ := by
  rw [quadraticSeq_diagonal_one_three hk, inv_diagonal_one_three]
  intro h
  have := congr_fun (congr_fun h 1) 1
  norm_num at this

end TauCeti.Examples.BroydenClass
