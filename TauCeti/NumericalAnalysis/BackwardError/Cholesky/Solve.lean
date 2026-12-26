/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.NumericalAnalysis.BackwardError.Cholesky.Basic
public import TauCeti.NumericalAnalysis.BackwardError.LU.Basic
public import TauCeti.NumericalAnalysis.BackwardError.Triangular
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Data.Matrix.Mul

/-!
# Backward error of the solution of a linear system by Cholesky factorization

A symmetric system `A x = b` is solved in floating-point arithmetic by computing a Cholesky
factor `R̂` of `A` (`TauCeti.IsRoundedCholesky`), then solving `R̂ᵀ y = b` by forward substitution
(`TauCeti.IsRoundedForwardSubstitution`) and `R̂ x = y` by back substitution
(`TauCeti.IsRoundedBackSubstitution`), every inner sum being evaluated in any order. If
`(n + 1) u < 1`, the computed `x̂` solves a nearby system exactly: `(A + ΔA) x̂ = b` with
`|ΔA| ≤ (3 γ_(n+1) + γ_(n+1)²) |R̂ᵀ| |R̂|` entrywise. The constant comes from composing the
residual bound `|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|` with the bounds `γₙ` of the two substitutions
(`TauCeti.exists_backwardError_of_factors`).

The right side involves the computed factor. Its size is controlled by the diagonal of `A`
(`TauCeti.IsRoundedCholeskyUpTo.one_sub_roundingGamma_mul_sum_sq_le`), which turns the entrywise
bound into a normwise one in the spectral norm: for `(n + 1) u < 1/2`,
`‖ΔA‖₂ ≤ (3 γ_(n+1) + γ_(n+1)²) n / (1 - γ_(n+1)) · ‖A‖₂`. No positive definiteness is assumed:
it is the existence of the computed factor, with its positive square-root arguments, that carries
the hypothesis.

## Main results

* `TauCeti.IsRoundedCholesky.exists_solve_backwardError`:
  `|ΔA| ≤ (3 γ_(n+1) + γ_(n+1)²) |R̂ᵀ| |R̂|`.
* `TauCeti.IsRoundedCholesky.exists_solve_norm_le`: for `(n + 1) u < 1/2`,
  `‖ΔA‖₂ ≤ (3 γ_(n+1) + γ_(n+1)²) n / (1 - γ_(n+1)) · ‖A‖₂`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Theorem 10.4, equations (10.6)–(10.7), p. 206. Theorem 10.4 states the constant `2 γ_(n+1)`
  in place of `3 γ_(n+1) + γ_(n+1)²`; its proof applies the row bound of the perturbation of
  `R̂` to the rows of the product `R̂ᵀ R̂`, as in the proof of Theorem 9.4 for LU factorization.
  The normwise bound corresponds to (10.7), with the corrected constant; the size of `R̂` is
  bounded here through the diagonal of `A`, which gives the factor `n / (1 - γ_(n+1))`. Under
  `n γ_(n+1) < 1` this is at most `n / (1 - n γ_(n+1))`, the factor obtained from the bound
  `‖R̂‖₂² ≤ ‖A‖₂ / (1 - n γ_(n+1))`.
-/

public section

noncomputable section

namespace TauCeti

open Matrix

variable {rnd : ℝ → ℝ} {u : ℝ} {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ} {b y x : Fin n → ℝ}

/-- **Solution of a linear system by Cholesky factorization.** Let `R` be a computed Cholesky
factor of a symmetric matrix `A`, let `y` be computed from `Rᵀ y = b` by forward substitution and
`x` from `R x = y` by back substitution. If `(n + 1) u < 1`, then `(A + ΔA) x = b` for some `ΔA`
with `|ΔA| ≤ (3 γ_(n+1) + γ_(n+1)²) |Rᵀ| |R|` entrywise. -/
theorem IsRoundedCholesky.exists_solve_backwardError (h : IsRoundedCholesky rnd u A R)
    (hA : A.IsSymm) (hy : IsRoundedForwardSubstitution rnd u Rᵀ b y)
    (hx : IsRoundedBackSubstitution rnd u R y x) (hn : ((n + 1 : ℕ) : ℝ) * u < 1) :
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, (A + ΔA) *ᵥ x = b ∧
      ∀ i j, |ΔA i j| ≤ (3 * roundingGamma u (n + 1) + roundingGamma u (n + 1) ^ 2) *
        (Rᵀ.map abs * R.map abs) i j := by
  obtain ⟨hR, hrun⟩ := isRoundedCholesky_iff.mp h
  have hn' : (n : ℝ) * u < 1 := natCast_mul_lt_one_of_le n.le_succ hn
  have hdiag (i : Fin n) : R i i ≠ 0 :=
    (hrun.diag_pos (lt_one_of_natCast_mul_lt_one (by omega) hn) i.isLt).ne'
  obtain ⟨ΔL, hL, -, hΔL⟩ := hy.exists_backwardError (fun _ _ hij ↦ hR hij) hdiag hn'
  obtain ⟨ΔU, hU, -, hΔU⟩ := hx.exists_backwardError hR hdiag hn'
  obtain ⟨ΔA, hA', hΔA⟩ :=
    exists_backwardError_of_factors (h.abs_residual_le hA hn) hL hΔL hU hΔU
  refine ⟨ΔA, hA', fun i j ↦ (hΔA i j).trans ?_⟩
  have hu := hx.unitRoundoff_nonneg i
  have hγ₀ := roundingGamma_nonneg hu hn'
  have hγ := roundingGamma_mono hu n.le_succ hn
  -- `γ_(n+1) + 2 γₙ + γₙ² ≤ 3 γ_(n+1) + γ_(n+1)²`
  refine mul_le_mul_of_nonneg_right ?_ (mul_apply_nonneg (fun _ _ ↦ abs_nonneg _)
    (fun _ _ ↦ abs_nonneg _) i j)
  nlinarith

section Norm

open scoped Matrix.Norms.L2Operator

/-- **Normwise backward error of the solution by Cholesky factorization.** Let `R` be a computed
Cholesky factor of a symmetric matrix `A`, and let `x` be computed from `Rᵀ y = b` and `R x = y`
by the two substitutions. If `(n + 1) u < 1/2`, that is `γ_(n+1) < 1`, then `(A + ΔA) x = b` for
some `ΔA` with `‖ΔA‖₂ ≤ (3 γ_(n+1) + γ_(n+1)²) n / (1 - γ_(n+1)) · ‖A‖₂`, in the spectral norm.

For `n ≥ 1` and `n γ_(n+1) < 1` the bound is at most
`(3 γ_(n+1) + γ_(n+1)²) n / (1 - n γ_(n+1)) · ‖A‖₂`. -/
theorem IsRoundedCholesky.exists_solve_norm_le (h : IsRoundedCholesky rnd u A R)
    (hA : A.IsSymm) (hy : IsRoundedForwardSubstitution rnd u Rᵀ b y)
    (hx : IsRoundedBackSubstitution rnd u R y x) (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) :
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, (A + ΔA) *ᵥ x = b ∧
      ‖ΔA‖ ≤ (3 * roundingGamma u (n + 1) + roundingGamma u (n + 1) ^ 2) * n /
        (1 - roundingGamma u (n + 1)) * ‖A‖ := by
  obtain ⟨ΔA, hA', hΔA⟩ := h.exists_solve_backwardError hA hy hx (by linarith)
  refine ⟨ΔA, hA', ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp [Subsingleton.elim ΔA 0]
  have hu := hx.unitRoundoff_nonneg ⟨0, hn0⟩
  have hγ₁ : roundingGamma u (n + 1) < 1 := by
    rw [roundingGamma_def, div_lt_one (by linarith)]
    linarith
  set γ := roundingGamma u (n + 1)
  have hγ₀ : 0 ≤ γ := roundingGamma_nonneg hu (by linarith)
  have hc : 0 ≤ 3 * γ + γ ^ 2 := by positivity
  -- in the Frobenius norm, `‖ΔA‖_F ≤ (3 γ + γ²) ‖Rᵀ‖_F ‖R‖_F = (3 γ + γ²) ∑ᵢⱼ rᵢⱼ²`
  have hF := frobenius_norm_le_of_abs_le_mul_map_abs (fun _ _ ↦ hc) hΔA
  rw [frobenius_norm_transpose, mul_assoc, ← sq, frobenius_norm_sq_eq_sum_norm_sq] at hF
  simp only [Real.norm_eq_abs, sq_abs] at hF
  -- the columns of `R` are controlled by the diagonal of `A`, and `|aⱼⱼ| ≤ ‖A‖₂`
  have hcol : (1 - γ) * ∑ i, ∑ j, R i j ^ 2 ≤ n * ‖A‖ := by
    obtain ⟨hT, hrun⟩ := isRoundedCholesky_iff.mp h
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ j, (1 - γ) * ∑ i, R i j ^ 2 ≤ ∑ _j : Fin n, ‖A‖ := Finset.sum_le_sum fun j _ ↦
          (hrun.one_sub_roundingGamma_mul_sum_sq_le (by linarith) (fun _ hp ↦ hT hp) j.isLt).trans
            ((Real.le_norm_self _).trans (norm_apply_le_l2_opNorm A j j))
      _ = n * ‖A‖ := by simp
  calc ‖ΔA‖ ≤ (3 * γ + γ ^ 2) * ∑ i, ∑ j, R i j ^ 2 := (l2_opNorm_le_frobenius_norm ΔA).trans hF
    _ ≤ (3 * γ + γ ^ 2) * (n * ‖A‖ / (1 - γ)) := by
        gcongr
        rw [le_div_iff₀ (by linarith), mul_comm]
        exact hcol
    _ = (3 * γ + γ ^ 2) * n / (1 - γ) * ‖A‖ := by ring

end Norm

end TauCeti
