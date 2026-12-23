/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Broyden
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Broyden's class with exact line searches on a quadratic: examples

These examples run `Matrix.quadraticSeq`, the quasi-Newton method with exact line searches and an
update from Broyden's class, on two strictly convex quadratics `q x = xᵀ A x / 2 - bᵀ x` in the
plane, from `x₀ = 0` and `H₀ = 1`. They are computed for every sequence `φ` of parameters, and
they show what quadratic termination (at most `n = 2` steps to the minimizer `A⁻¹ b`, and
`H_n = A⁻¹` if no earlier step reaches it) does and does not give.

* *The quadratic with `A = diag(1, 2)` and `b = (1, 1)`.* For every `φ`, `x₁ = (2/3, 2/3)` and
  `H₁ = [[51 + 4 φ₀, -(3 + 2 φ₀)], [-(3 + 2 φ₀), 24 + φ₀]] / 45`; for BFGS (`φ₀ = 1`) this is
  `[[11/9, -1/9], [-1/9, 5/9]]` and for DFP (`φ₀ = 0`) it is `[[17/15, -1/15], [-1/15, 8/15]]`.
  Since `45 xᵀ H₁ x = 15 (x₁ + x₂)² + (9 + φ₀)(2 x₁ - x₂)²`, the matrix `H₁` has determinant
  `(9 + φ₀)/15` and is positive definite exactly when `φ₀ > -9`. If `φ₀ ≠ -9`, then, whatever the
  later parameters, `x₂ = A⁻¹ b = (1, 1/2)` and `H₂ = A⁻¹ = diag(1, 1/2)`, and the sequence stays
  there. If `φ₀ = -9`, then `H₁ = [[1/3, 1/3], [1/3, 1/3]]` is singular and kills the gradient
  `g₁ = (-1/3, 1/3)`, so every later step is `0` and the minimizer is never reached. So the
  sequence reaches `A⁻¹ b` exactly when `φ₀ ≠ -9`: quadratic termination needs some lower bound
  on the parameters, of which `φ ≥ 0` is one.
* *The quadratic with `A = diag(1, 3)` and `b = (1, 0)`.* The first gradient is an eigenvector of
  `A`, so `x₁ = (1, 0) = A⁻¹ b`, and `H_k = 1 ≠ A⁻¹` for every `k` and every `φ`. So the
  conclusion `H_n = A⁻¹` of quadratic termination needs every `x_k` with `k < n` to differ from the
  minimizer.

## References

* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Review 19
  (1977), 46-89: Theorem 8.1, with the exact step (8.4) and Broyden's class (8.6).
-/

public section

open Matrix

namespace TauCeti.Examples.BroydenClass

/-! ### The quadratic with `A = diag(1, 2)` and `b = (1, 1)` -/

/-- The inverse of `diag(1, a)` is `diag(1, a⁻¹)` for `a ≠ 0`. -/
private theorem inv_diagonal_one {a : ℝ} (ha : a ≠ 0) :
    (diagonal ![1, a])⁻¹ = diagonal ![1, a⁻¹] := by
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i; fin_cases i <;> simp [ha]

/-- **The first step on `diag(1, 2)`.** For every sequence of parameters `φ`, the first step from
`x₀ = 0` and `H₀ = 1` on the quadratic with `A = diag(1, 2)` and `b = (1, 1)` gives
`x₁ = (2/3, 2/3)` and `H₁ = [[51 + 4 φ₀, -(3 + 2 φ₀)], [-(3 + 2 φ₀), 24 + φ₀]] / 45`. -/
theorem quadraticSeq_diagonal_one_two_one (φ : ℕ → ℝ) :
    quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1 =
      (![2 / 3, 2 / 3], !![(51 + 4 * φ 0) / 45, -(3 + 2 * φ 0) / 45;
        -(3 + 2 * φ 0) / 45, (24 + φ 0) / 45]) := by
  rw [quadraticSeq_succ, quadraticSeq_zero,
    quadraticStep_def _ _ _ _ (g := ![-1, -1]) (d := ![-1, -1]) (s := ![2 / 3, 2 / 3])
      (by ext i; fin_cases i <;> simp)
      (by ext i; fin_cases i <;> simp)
      (by ext i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two, mulVec_diagonal])]
  have hy : diagonal ![(1 : ℝ), 2] *ᵥ ![2 / 3, 2 / 3] = ![2 / 3, 4 / 3] := by
    ext i; fin_cases i <;> norm_num [mulVec_diagonal]
  refine Prod.ext (by ext i; fin_cases i <;> simp) ?_
  rw [hy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [broydenInvUpdate_def, dfpInvUpdate_def, bfgsInvUpdate_def, bfgsUpdate_def,
      dfpUpdate_def, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.one_apply, vecMulVec_apply, vecMul, mulVec] <;> ring

/-- The BFGS matrix after the first step on `diag(1, 2)` is `[[11/9, -1/9], [-1/9, 5/9]]`. -/
theorem quadraticSeq_diagonal_one_two_one_of_eq_one {φ : ℕ → ℝ} (hφ : φ 0 = 1) :
    quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1 =
      (![2 / 3, 2 / 3], !![11 / 9, -1 / 9; -1 / 9, 5 / 9]) := by
  rw [quadraticSeq_diagonal_one_two_one, hφ]
  norm_num

/-- The DFP matrix after the first step on `diag(1, 2)` is
`[[17/15, -1/15], [-1/15, 8/15]]`. -/
theorem quadraticSeq_diagonal_one_two_one_of_eq_zero {φ : ℕ → ℝ} (hφ : φ 0 = 0) :
    quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1 =
      (![2 / 3, 2 / 3], !![17 / 15, -1 / 15; -1 / 15, 8 / 15]) := by
  rw [quadraticSeq_diagonal_one_two_one, hφ]
  norm_num

/-- The matrix after the first step on `diag(1, 2)` has determinant `(9 + φ₀) / 15`. -/
theorem det_quadraticSeq_diagonal_one_two_one (φ : ℕ → ℝ) :
    (quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1).2.det = (9 + φ 0) / 15 := by
  rw [quadraticSeq_diagonal_one_two_one, det_fin_two_of]
  ring

/-- **The matrix after the first step on `diag(1, 2)` is positive definite exactly when
`φ₀ > -9`.** Its quadratic form is `(15 (x₁ + x₂)² + (9 + φ₀)(2 x₁ - x₂)²) / 45`. -/
theorem posDef_quadraticSeq_diagonal_one_two_one_iff (φ : ℕ → ℝ) :
    (quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 1).2.PosDef ↔ -9 < φ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.det_pos
    rw [det_quadraticSeq_diagonal_one_two_one] at this
    linarith
  rw [quadraticSeq_diagonal_one_two_one]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hq : star x ⬝ᵥ (!![(51 + 4 * φ 0) / 45, -(3 + 2 * φ 0) / 45;
      -(3 + 2 * φ 0) / 45, (24 + φ 0) / 45] *ᵥ x) =
        (15 * (x 0 + x 1) ^ 2 + (9 + φ 0) * (2 * x 0 - x 1) ^ 2) / 45 := by
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, mulVec, cons_val_zero, cons_val_one,
      of_apply]
    ring
  rw [hq]
  by_cases h2 : 2 * x 0 - x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp <;> linarith)
    have : 0 < (x 0 + x 1) ^ 2 := by
      rw [show x 0 + x 1 = 3 * x 0 by linarith]
      positivity
    have : 0 ≤ (9 + φ 0) * (2 * x 0 - x 1) ^ 2 := by rw [h2]; simp
    linarith
  · have : 0 < (9 + φ 0) * (2 * x 0 - x 1) ^ 2 := by
      have := pow_pos (abs_pos.2 h2) 2
      rw [sq_abs] at this
      exact mul_pos (by linarith) this
    positivity

/-- **Termination on `diag(1, 2)`.** If `φ₀ ≠ -9`, then for every choice of the later parameters
the second step on the quadratic with `A = diag(1, 2)` and `b = (1, 1)` reaches the minimizer
`A⁻¹ b = (1, 1/2)` with the matrix `H₂ = A⁻¹`. -/
theorem quadraticSeq_diagonal_one_two_two {φ : ℕ → ℝ} (hφ : φ 0 ≠ -9) :
    quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 2 =
      ((diagonal ![1, 2])⁻¹ *ᵥ ![1, 1], (diagonal ![1, 2])⁻¹) := by
  have hc : 9 + φ 0 ≠ 0 := fun h ↦ hφ (by linarith)
  rw [quadraticSeq_succ, quadraticSeq_diagonal_one_two_one,
    quadraticStep_def _ _ _ _ (g := ![-1 / 3, 1 / 3])
      (d := ![-(2 * (9 + φ 0)) / 45, (9 + φ 0) / 45]) (s := ![1 / 3, -1 / 6])
      (by ext i; fin_cases i <;> norm_num [mulVec_diagonal])
      (by ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
      (by
        ext i
        fin_cases i
        · norm_num [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
          field_simp
        · norm_num [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
          field_simp
          norm_num)]
  have hy : diagonal ![(1 : ℝ), 2] *ᵥ ![1 / 3, -1 / 6] = ![1 / 3, -1 / 3] := by
    ext i; fin_cases i <;> norm_num [mulVec_diagonal]
  rw [hy, inv_diagonal_one two_ne_zero]
  refine Prod.ext (by ext i; fin_cases i <;> norm_num [mulVec_diagonal]) ?_
  have hyHy : ![(1 : ℝ) / 3, -1 / 3] ⬝ᵥ (!![(51 + 4 * φ 0) / 45, -(3 + 2 * φ 0) / 45;
      -(3 + 2 * φ 0) / 45, (24 + φ 0) / 45] *ᵥ ![1 / 3, -1 / 3]) = (9 + φ 0) / 45 := by
    norm_num [dotProduct, Fin.sum_univ_two, mulVec]
    ring
  dsimp only
  rw [broydenInvUpdate_def, dfpInvUpdate_def, hyHy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bfgsInvUpdate_def, dfpUpdate_def, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.one_apply, vecMulVec_apply, vecMul, mulVec, vecHead, vecTail] <;> field_simp <;> ring

/-- If `φ₀ ≠ -9`, the sequence on `diag(1, 2)` stays at `(A⁻¹ b, A⁻¹)` from the second step on. -/
theorem quadraticSeq_diagonal_one_two_of_two_le {φ : ℕ → ℝ} (hφ : φ 0 ≠ -9) {k : ℕ}
    (hk : 2 ≤ k) :
    quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 k =
      ((diagonal ![1, 2])⁻¹ *ᵥ ![1, 1], (diagonal ![1, 2])⁻¹) := by
  induction k, hk using Nat.le_induction with
  | base => exact quadraticSeq_diagonal_one_two_two hφ
  | succ k _ ih =>
    rw [quadraticSeq_succ, ih, quadraticStep_eq_self_of_mulVec_eq_zero]
    rw [inv_diagonal_one two_ne_zero]
    ext i; fin_cases i <;> norm_num [mulVec_diagonal, vecHead, vecTail]

/-- **The parameter `-9` stalls the method on `diag(1, 2)`.** If `φ₀ = -9`, the matrix after the
first step is the singular `[[1/3, 1/3], [1/3, 1/3]]`, which sends the gradient
`g₁ = (-1/3, 1/3)` to `0`, so the sequence stays at `x₁ = (2/3, 2/3)` from the first step on. -/
theorem quadraticSeq_diagonal_one_two_of_eq_neg_nine {φ : ℕ → ℝ} (hφ : φ 0 = -9) {k : ℕ}
    (hk : 1 ≤ k) :
    quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 k =
      (![2 / 3, 2 / 3], !![1 / 3, 1 / 3; 1 / 3, 1 / 3]) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [quadraticSeq_diagonal_one_two_one, hφ]
    norm_num
  | succ k _ ih =>
    rw [quadraticSeq_succ, ih, quadraticStep_eq_self_of_mulVec_eq_zero]
    ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- **Quadratic termination on `diag(1, 2)` holds exactly when `φ₀ ≠ -9`.** Some iterate of the
method on the quadratic with `A = diag(1, 2)` and `b = (1, 1)` is the minimizer `A⁻¹ b` if and only
if `φ₀ ≠ -9`. So `Matrix.quadraticSeq` does not terminate for every choice of the parameters, and
the hypothesis `0 ≤ φ k` of quadratic termination cannot simply be dropped. -/
theorem exists_quadraticSeq_diagonal_one_two_eq_iff (φ : ℕ → ℝ) :
    (∃ k, (quadraticSeq (diagonal ![1, 2]) ![1, 1] φ 0 1 k).1 = (diagonal ![1, 2])⁻¹ *ᵥ ![1, 1])
      ↔ φ 0 ≠ -9 := by
  refine ⟨fun ⟨k, hk⟩ hφ ↦ ?_, fun hφ ↦ ⟨2, by rw [quadraticSeq_diagonal_one_two_two hφ]⟩⟩
  rw [inv_diagonal_one two_ne_zero] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have := congr_fun hk 0
    norm_num [mulVec_diagonal] at this
  · rw [quadraticSeq_diagonal_one_two_of_eq_neg_nine hφ hk1] at hk
    have := congr_fun hk 0
    norm_num [mulVec_diagonal] at this

/-! ### The quadratic with `A = diag(1, 3)` and `b = (1, 0)` -/

/-- **One step on `diag(1, 3)`.** For every sequence of parameters `φ`, the method on the
quadratic with `A = diag(1, 3)` and `b = (1, 0)` from `x₀ = 0` and `H₀ = 1` reaches `x₁ = (1, 0)`
with `H₁ = 1` and stays there: the first gradient `(-1, 0)` is an eigenvector of `A`. -/
theorem quadraticSeq_diagonal_one_three {φ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    quadraticSeq (diagonal ![1, 3]) ![1, 0] φ 0 1 k = (![1, 0], 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [quadraticSeq_succ, quadraticSeq_zero,
      quadraticStep_def _ _ _ _ (g := ![-1, 0]) (d := ![-1, 0]) (s := ![1, 0])
        (by ext i; fin_cases i <;> simp)
        (by ext i; fin_cases i <;> simp)
        (by ext i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two, mulVec_diagonal])]
    have hy : diagonal ![(1 : ℝ), 3] *ᵥ ![1, 0] = ![1, 0] := by
      ext i; fin_cases i <;> norm_num [mulVec_diagonal]
    refine Prod.ext (by ext i; fin_cases i <;> simp) ?_
    dsimp only
    rw [hy]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [broydenInvUpdate_def, dfpInvUpdate_def, bfgsInvUpdate_def, bfgsUpdate_def,
        dfpUpdate_def, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.one_apply, vecMulVec_apply, vecMul, mulVec]
  | succ k _ ih =>
    rw [quadraticSeq_succ, ih, quadraticStep_eq_self_of_mulVec_eq_zero]
    ext i; fin_cases i <;> norm_num [mulVec_diagonal, vecHead, vecTail]

/-- **Early termination on `diag(1, 3)`.** The first step on the quadratic with `A = diag(1, 3)`
and `b = (1, 0)` reaches the minimizer: `x₁ = A⁻¹ b`, for any parameters. -/
theorem quadraticSeq_diagonal_one_three_one_fst (φ : ℕ → ℝ) :
    (quadraticSeq (diagonal ![1, 3]) ![1, 0] φ 0 1 1).1 = (diagonal ![1, 3])⁻¹ *ᵥ ![1, 0] := by
  rw [inv_diagonal_one three_ne_zero, quadraticSeq_diagonal_one_three le_rfl]
  ext i; fin_cases i <;> norm_num [mulVec_diagonal]

/-- **No matrix of the sequence on `diag(1, 3)` is `A⁻¹`.** On the quadratic with
`A = diag(1, 3)` and `b = (1, 0)`, every `H_k` is `1`, for any parameters, although `x₁` is already
the minimizer (`TauCeti.Examples.BroydenClass.quadraticSeq_diagonal_one_three_one_fst`). So the
conclusion `H_n = A⁻¹` of quadratic termination needs every `x_k` with `k < n` to differ from the
minimizer. -/
theorem quadraticSeq_diagonal_one_three_snd_ne (φ : ℕ → ℝ) (k : ℕ) :
    (quadraticSeq (diagonal ![1, 3]) ![1, 0] φ 0 1 k).2 ≠ (diagonal ![1, 3])⁻¹ := by
  have h1 : (quadraticSeq (diagonal ![1, 3]) ![1, 0] φ 0 1 k).2 = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [quadraticSeq_zero]
    · rw [quadraticSeq_diagonal_one_three hk]
  rw [h1, inv_diagonal_one three_ne_zero]
  intro h
  have := congr_fun (congr_fun h 1) 1
  norm_num at this

end TauCeti.Examples.BroydenClass
