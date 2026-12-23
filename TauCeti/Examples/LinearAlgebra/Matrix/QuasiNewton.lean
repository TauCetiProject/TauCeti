/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Inverse
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.LeastChange
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Star.Real

/-!
# The BFGS and DFP updates: examples

These examples compute the BFGS and DFP updates of small real matrices. They also show that
`sᵀ B s ≠ 0` cannot be dropped from `Matrix.bfgsUpdate_mulVec` and `Matrix.inv_bfgsUpdate`, nor
`sᵀ y ≠ 0` from `Matrix.dfpUpdate_posDef_iff`, nor positive definiteness of the weight from
`Matrix.bfgsInvUpdate_least_change`.

* *The updates of the identity.* On `ℝ²` with `s = (1, 0)` and `y = (2, 1)`, the BFGS update of
  `1` is `[[2, 1], [1, 3/2]]` and the DFP update is `[[2, 1], [1, 7/4]]`; they differ. Their
  inverses are `[[3/4, -1/2], [-1/2, 1]]` and `[[7/10, -2/5], [-2/5, 4/5]]`, which are the inverse
  BFGS and inverse DFP updates of `1` (`Matrix.inv_bfgsUpdate`, `Matrix.inv_dfpUpdate`).
* *A matrix with `sᵀ B s = 0`.* For `B = [[0, 1], [1, 0]]`, `s = (1, 0)` and `y = (1, 1)`, the BFGS
  formula gives `[[1, 2], [2, 1]]`, which sends `s` to `(1, 2) ≠ y`, and whose inverse is not the
  inverse BFGS update `diag(1, 0)` of `B⁻¹ = B`. So the hypothesis `sᵀ B s ≠ 0` of
  `Matrix.bfgsUpdate_mulVec` and of `Matrix.inv_bfgsUpdate` cannot be dropped.
* *Positive definiteness.* For `B = diag(2, 1)`, `s = (1, 0)` and `y = (0, 1)`, so that `sᵀ y = 0`,
  the BFGS update is the singular `diag(0, 1)`, while the DFP update is `B` itself, which is
  positive definite. So the "only if" direction of `Matrix.dfpUpdate_posDef_iff` needs
  `sᵀ y ≠ 0`. For `y = (-1, 0)` both updates are `diag(-1, 1)`, which is not positive definite.
* *The least-change characterization.* With the weight `W = 1`, `B = 0` and `s = y = (1, 0)`, the
  DFP update is `diag(1, 0)`; the symmetric `X` with `X s = s` are the `diag(1, c)`, with objective
  `1 + c²`, least at `c = 0`. With the symmetric indefinite weight `M = diag(2, -1, 1)` on `ℝ³`,
  `y = (1, 1, 0)` and `s = M y = (2, -1, 0)`, the objective of `Matrix.bfgsInvUpdate_least_change`
  at the feasible matrices `bfgsInvUpdate 0 s y + t Z`, for the symmetric `Z` with rows
  `(0, 0, 1)`, `(0, 0, -1)`, `(1, -1, 0)`, is `1 - t²`, unbounded below. So positive definiteness
  of the weight cannot be dropped.

## References

* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Review 19
  (1977), 46-89: Section 7.
-/

public section

open Matrix

namespace TauCeti.Examples.QuasiNewton

/-! ### The updates of the identity -/

/-- The BFGS update of `1` along `s = (1, 0)` with `y = (2, 1)` is `[[2, 1], [1, 3/2]]`. -/
theorem bfgsUpdate_one_eq :
    bfgsUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![2, 1] = !![2, 1; 1, 3 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bfgsUpdate_def, dotProduct, Fin.sum_univ_two]

/-- The DFP update of `1` along `s = (1, 0)` with `y = (2, 1)` is `[[2, 1], [1, 7/4]]`. -/
theorem dfpUpdate_one_eq :
    dfpUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![2, 1] = !![2, 1; 1, 7 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dfpUpdate_def, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply]

/-- The BFGS and DFP updates of `1` along `s = (1, 0)` with `y = (2, 1)` are different, although
both satisfy the secant equation; neither formula can stand for the other. -/
theorem bfgsUpdate_one_ne_dfpUpdate_one :
    bfgsUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![2, 1] ≠
      dfpUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![2, 1] := by
  rw [bfgsUpdate_one_eq, dfpUpdate_one_eq]
  intro h
  have := congr_fun (congr_fun h 1) 1
  norm_num at this

/-- The inverse BFGS update of `1` along `s = (1, 0)` with `y = (2, 1)`. -/
theorem bfgsInvUpdate_one_eq :
    bfgsInvUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![2, 1] =
      !![3 / 4, -1 / 2; -1 / 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bfgsInvUpdate_def, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply]

/-- The inverse DFP update of `1` along `s = (1, 0)` with `y = (2, 1)`. -/
theorem dfpInvUpdate_one_eq :
    dfpInvUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![2, 1] =
      !![7 / 10, -2 / 5; -2 / 5, 4 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dfpInvUpdate_def, dotProduct, Fin.sum_univ_two]

/-- The inverse of the BFGS update of `1` along `s = (1, 0)` with `y = (2, 1)` is
`[[3/4, -1/2], [-1/2, 1]]`, by `Matrix.inv_bfgsUpdate`. -/
theorem inv_bfgsUpdate_one_eq :
    (bfgsUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![2, 1])⁻¹ =
      !![3 / 4, -1 / 2; -1 / 2, 1] := by
  rw [inv_bfgsUpdate 1 (by simp) (by simp) (by simp), inv_one, bfgsInvUpdate_one_eq]

/-- The inverse of the DFP update of `1` along `s = (1, 0)` with `y = (2, 1)` is
`[[7/10, -2/5], [-2/5, 4/5]]`, by `Matrix.inv_dfpUpdate`. -/
theorem inv_dfpUpdate_one_eq :
    (dfpUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![2, 1])⁻¹ =
      !![7 / 10, -2 / 5; -2 / 5, 4 / 5] := by
  rw [inv_dfpUpdate 1 (by simp) (by simp [dotProduct, Fin.sum_univ_two]; norm_num), inv_one,
    dfpInvUpdate_one_eq]

/-! ### A matrix with `sᵀ B s = 0` -/

/-- The BFGS formula for `B = [[0, 1], [1, 0]]`, `s = (1, 0)` and `y = (1, 1)` gives
`[[1, 2], [2, 1]]`. -/
theorem bfgsUpdate_swap_eq :
    bfgsUpdate !![(0 : ℝ), 1; 1, 0] ![1, 0] ![1, 1] = !![1, 2; 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bfgsUpdate_def, dotProduct, Fin.sum_univ_two]

/-- **The secant equation of BFGS needs `sᵀ B s ≠ 0`.** For `B = [[0, 1], [1, 0]]`,
`s = (1, 0)` and `y = (1, 1)`, `sᵀ y ≠ 0` but `sᵀ B s = 0`, and the BFGS formula does not send
`s` to `y`. So the hypothesis `sᵀ B s ≠ 0` of `Matrix.bfgsUpdate_mulVec` cannot be dropped. -/
theorem bfgsUpdate_swap_mulVec_ne :
    (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 1] ≠ 0 ∧
      (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (!![(0 : ℝ), 1; 1, 0] *ᵥ ![1, 0]) = 0 ∧
      bfgsUpdate !![(0 : ℝ), 1; 1, 0] ![1, 0] ![1, 1] *ᵥ ![1, 0] ≠ ![1, 1] := by
  refine ⟨by simp, by simp [mulVec, dotProduct, Fin.sum_univ_two], ?_⟩
  rw [bfgsUpdate_swap_eq]
  intro h
  have := congr_fun h 1
  norm_num at this

/-- The matrix `[[0, 1], [1, 0]]` is its own inverse. -/
theorem inv_swap : (!![(0 : ℝ), 1; 1, 0])⁻¹ = !![0, 1; 1, 0] :=
  inv_eq_left_inv (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num)

/-- The inverse BFGS update of `[[0, 1], [1, 0]]` along `s = (1, 0)` with `y = (1, 1)` is the
singular matrix `diag(1, 0)`. -/
theorem bfgsInvUpdate_swap_eq :
    bfgsInvUpdate !![(0 : ℝ), 1; 1, 0] ![1, 0] ![1, 1] = diagonal ![1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bfgsInvUpdate_def, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply]

/-- **The inverse of the BFGS update needs `sᵀ B s ≠ 0`.** For the invertible
`B = [[0, 1], [1, 0]]`, `s = (1, 0)` and `y = (1, 1)`, for which `sᵀ y ≠ 0` but `sᵀ B s = 0`
(`TauCeti.Examples.QuasiNewton.bfgsUpdate_swap_mulVec_ne`), the inverse of the BFGS formula
`[[1, 2], [2, 1]]` is not the inverse BFGS update `diag(1, 0)` of `B⁻¹`. So the hypothesis
`sᵀ B s ≠ 0` of `Matrix.inv_bfgsUpdate` cannot be dropped. -/
theorem inv_bfgsUpdate_swap_ne :
    (!![(0 : ℝ), 1; 1, 0]).det ≠ 0 ∧
      (bfgsUpdate !![(0 : ℝ), 1; 1, 0] ![1, 0] ![1, 1])⁻¹ ≠
        bfgsInvUpdate (!![(0 : ℝ), 1; 1, 0])⁻¹ ![1, 0] ![1, 1] := by
  refine ⟨by simp [det_fin_two_of], ?_⟩
  have hinv : (!![(1 : ℝ), 2; 2, 1])⁻¹ = !![-1 / 3, 2 / 3; 2 / 3, -1 / 3] :=
    inv_eq_left_inv (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num)
  rw [bfgsUpdate_swap_eq, inv_swap, bfgsInvUpdate_swap_eq, hinv]
  intro h
  have := congr_fun (congr_fun h 1) 1
  norm_num at this

/-! ### Positive definiteness -/

/-- The BFGS update of `diag(2, 1)` along `s = (1, 0)` with `y = (0, 1)`, for which `sᵀ y = 0`, is
the singular matrix `diag(0, 1)`. -/
theorem bfgsUpdate_diagonal_eq :
    bfgsUpdate (diagonal ![(2 : ℝ), 1]) ![1, 0] ![0, 1] = diagonal ![0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bfgsUpdate_def, dotProduct, Fin.sum_univ_two, mulVec_diagonal, vecMul_diagonal,
      vecMulVec_apply]

/-- The DFP update of `diag(2, 1)` along `s = (1, 0)` with `y = (0, 1)` returns `diag(2, 1)`,
since `sᵀ y = 0` and its reciprocal is `0`. -/
theorem dfpUpdate_diagonal_eq :
    dfpUpdate (diagonal ![(2 : ℝ), 1]) ![1, 0] ![0, 1] = diagonal ![2, 1] := by
  simp [dfpUpdate_def, dotProduct, Fin.sum_univ_two]

/-- **The "only if" direction of `Matrix.dfpUpdate_posDef_iff` needs `sᵀ y ≠ 0`.** For the
positive definite `B = diag(2, 1)`, `s = (1, 0)` and `y = (0, 1)`, the DFP update is positive
definite although `0 < sᵀ y` fails. So the hypothesis `sᵀ y ≠ 0` cannot be dropped. The BFGS
update, for which `Matrix.bfgsUpdate_posDef_iff` assumes only `s ≠ 0`, is not positive definite. -/
theorem posDef_dfpUpdate_diagonal :
    (diagonal ![(2 : ℝ), 1]).PosDef ∧
      (dfpUpdate (diagonal ![(2 : ℝ), 1]) ![1, 0] ![0, 1]).PosDef ∧
      ¬ 0 < (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] ∧
      ¬ (bfgsUpdate (diagonal ![(2 : ℝ), 1]) ![1, 0] ![0, 1]).PosDef := by
  have hB : (diagonal ![(2 : ℝ), 1]).PosDef :=
    posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  rw [dfpUpdate_diagonal_eq, bfgsUpdate_diagonal_eq]
  exact ⟨hB, hB, by simp, fun h ↦ by norm_num at h⟩

/-- The BFGS update of `diag(2, 1)` along `s = (1, 0)` with `y = (-1, 0)`, for which `sᵀ y = -1`,
is `diag(-1, 1)`. -/
theorem bfgsUpdate_diagonal_neg_eq :
    bfgsUpdate (diagonal ![(2 : ℝ), 1]) ![1, 0] ![-1, 0] = diagonal ![-1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bfgsUpdate_def, dotProduct, Fin.sum_univ_two, mulVec_diagonal, vecMul_diagonal,
      vecMulVec_apply]

/-- The DFP update of `diag(2, 1)` along `s = (1, 0)` with `y = (-1, 0)`, for which `sᵀ y = -1`,
is `diag(-1, 1)`. -/
theorem dfpUpdate_diagonal_neg_eq :
    dfpUpdate (diagonal ![(2 : ℝ), 1]) ![1, 0] ![-1, 0] = diagonal ![-1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dfpUpdate_def, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply,
      vecMulVec_apply]

/-- For `B = diag(2, 1)`, `s = (1, 0)` and `y = (-1, 0)`, for which `sᵀ y < 0`, neither update is
positive definite, as `Matrix.bfgsUpdate_posDef_iff` and `Matrix.dfpUpdate_posDef_iff` predict. -/
theorem not_posDef_updates_diagonal_neg :
    ¬ (bfgsUpdate (diagonal ![(2 : ℝ), 1]) ![1, 0] ![-1, 0]).PosDef ∧
      ¬ (dfpUpdate (diagonal ![(2 : ℝ), 1]) ![1, 0] ![-1, 0]).PosDef := by
  rw [bfgsUpdate_diagonal_neg_eq, dfpUpdate_diagonal_neg_eq, and_self]
  exact fun h ↦ by norm_num at h

/-! ### The least-change characterization -/

/-- The DFP update of `0` along `s = y = (1, 0)` is `diag(1, 0)`. -/
theorem dfpUpdate_zero_left_eq :
    dfpUpdate (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![1, 0] = diagonal ![1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dfpUpdate_def, dotProduct, Fin.sum_univ_two]

/-- The symmetric `X` on `ℝ²` with `X s = s` for `s = (1, 0)` are the matrices `diag(1, c)`. -/
theorem isSymm_and_mulVec_eq_iff {X : Matrix (Fin 2) (Fin 2) ℝ} :
    X.IsSymm ∧ X *ᵥ ![1, 0] = ![1, 0] ↔ ∃ c, X = diagonal ![1, c] := by
  constructor
  · rintro ⟨hX, hXs⟩
    have h0 := congr_fun hXs 0
    have h1 := congr_fun hXs 1
    have h10 : X 0 1 = X 1 0 := by simpa using hX.apply 1 0
    simp only [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero] at h0 h1
    refine ⟨X 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h10]
  · rintro ⟨c, rfl⟩
    exact ⟨isSymm_diagonal _, by ext i; fin_cases i <;> simp [mulVec_diagonal]⟩

/-- With the weight `W = 1` and `B = 0`, the objective of `Matrix.dfpUpdate_least_change` at
`diag(1, c)` is `1 + c²`. It is least at `c = 0`, that is at the DFP update `diag(1, 0)` of `0`
(`TauCeti.Examples.QuasiNewton.dfpUpdate_zero_left_eq`). -/
theorem trace_least_change_diagonal (c : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (diagonal ![1, c] - 0) * 1⁻¹ *
      (diagonal ![1, c] - 0)).trace = 1 + c ^ 2 := by
  simp [trace, Fin.sum_univ_two, sq]

/-- The symmetric weight `M = diag(2, -1, 1)` on `ℝ³` is not positive definite. -/
theorem not_posDef_diagonal_two_neg_one_one : ¬ (diagonal ![(2 : ℝ), -1, 1]).PosDef := fun h ↦ by
  have := posDef_diagonal_iff.1 h 1
  norm_num at this

/-- The inverse BFGS update of `0` along `s = (2, -1, 0)` with `y = (1, 1, 0)` is `s sᵀ`, since
`sᵀ y = 1`. -/
theorem bfgsInvUpdate_zero_left_eq :
    bfgsInvUpdate (0 : Matrix (Fin 3) (Fin 3) ℝ) ![2, -1, 0] ![1, 1, 0] =
      !![4, -2, 0; -2, 1, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bfgsInvUpdate_def, dfpUpdate_def, dotProduct, Fin.sum_univ_three]

/-- With the indefinite weight `M = diag(2, -1, 1)`, `y = (1, 1, 0)`, `s = M y = (2, -1, 0)` and
`H = 0`, the objective `trace (M⁻¹ (X - H) M⁻¹ (X - H))` of
`Matrix.bfgsInvUpdate_least_change` at `X = bfgsInvUpdate H s y + t Z`, for the symmetric `Z` with
rows `(0, 0, 1)`, `(0, 0, -1)`, `(1, -1, 0)`, is `1 - t²`. -/
theorem trace_least_change_indefinite (t : ℝ) :
    ((diagonal ![(2 : ℝ), -1, 1])⁻¹ *
        (bfgsInvUpdate 0 ![2, -1, 0] ![1, 1, 0] + t • !![0, 0, 1; 0, 0, -1; 1, -1, 0] - 0) *
        (diagonal ![(2 : ℝ), -1, 1])⁻¹ *
        (bfgsInvUpdate 0 ![2, -1, 0] ![1, 1, 0] + t • !![0, 0, 1; 0, 0, -1; 1, -1, 0] - 0)).trace =
      1 - t ^ 2 := by
  have hM : (diagonal ![(2 : ℝ), -1, 1])⁻¹ = diagonal ![1 / 2, -1, 1] := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> norm_num
  rw [bfgsInvUpdate_zero_left_eq, hM, sub_zero]
  simp [trace, Fin.sum_univ_three, Matrix.mul_apply]
  ring

/-- **The least-change characterization needs a positive definite weight.** For the symmetric,
indefinite `M = diag(2, -1, 1)`, `y = (1, 1, 0)` and `s = (2, -1, 0)`, we have `M y = s`, and for
every `C` there is a symmetric `X` with `X y = s` whose objective `trace (M⁻¹ (X - H) M⁻¹ (X - H))`
in `Matrix.bfgsInvUpdate_least_change`, with `H = 0`, is less than `C`. So no such `X` minimizes the
objective, and the hypothesis that `M` is positive definite, which fails here by
`TauCeti.Examples.QuasiNewton.not_posDef_diagonal_two_neg_one_one`, cannot be dropped. An
explicit family of such `X`, with objective `1 - t²`, is given in
`TauCeti.Examples.QuasiNewton.trace_least_change_indefinite`. -/
theorem exists_trace_least_change_lt :
    diagonal ![(2 : ℝ), -1, 1] *ᵥ ![1, 1, 0] = ![2, -1, 0] ∧
      ∀ C : ℝ, ∃ X : Matrix (Fin 3) (Fin 3) ℝ, X.IsSymm ∧ X *ᵥ ![1, 1, 0] = ![2, -1, 0] ∧
        ((diagonal ![(2 : ℝ), -1, 1])⁻¹ * (X - 0) * (diagonal ![(2 : ℝ), -1, 1])⁻¹ *
          (X - 0)).trace < C := by
  refine ⟨by ext i; fin_cases i <;> simp [mulVec_diagonal], fun C ↦ ?_⟩
  set Z : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, -1; 1, -1, 0]
  refine ⟨bfgsInvUpdate 0 ![2, -1, 0] ![1, 1, 0] + (|C| + 2) • Z, ?_, ?_, ?_⟩
  · refine (isSymm_zero.bfgsInvUpdate _ _).add (IsSymm.smul ?_ _)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  · rw [add_mulVec, bfgsInvUpdate_mulVec _ (by simp [dotProduct, Fin.sum_univ_three]; norm_num),
      smul_mulVec, add_eq_left]
    ext i
    fin_cases i <;> simp [Z]
  · rw [trace_least_change_indefinite]
    nlinarith [neg_abs_le C, abs_nonneg C]

end TauCeti.Examples.QuasiNewton
