/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.NumericalAnalysis.BackwardError.Cholesky.Basic
public import TauCeti.NumericalAnalysis.BackwardError.Triangular
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.NumericalAnalysis.BackwardError.LU.Basic

/-!
# Backward error of the solution of a linear system by Cholesky factorization

A symmetric linear system `A x = b` is solved in floating-point arithmetic by computing an upper
triangular Cholesky factor `R̂` of `A` (`TauCeti.IsRoundedCholesky`), then solving `R̂ᵀ y = b` by
forward substitution (`TauCeti.IsRoundedForwardSubstitution`) and `R̂ x = y` by back substitution
(`TauCeti.IsRoundedBackSubstitution`), every inner sum being evaluated in any order.

Under the standard model with unit roundoff `u` and `(n + 1) u < 1`, combining the factorization
residual bound `|R̂ᵀ R̂ - A| ≤ γ_(n+1) |R̂ᵀ| |R̂|` (`TauCeti.IsRoundedCholesky.abs_residual_le`)
with the backward errors of forward and back substitution (`γ_n ≤ γ_(n+1)`) via
`TauCeti.exists_backwardError_of_factors` shows that the computed solution `x̂` satisfies
`(A + ΔA) x̂ = b` with `|ΔA| ≤ (3 γ_(n+1) + γ_(n+1)²) |R̂ᵀ| |R̂|` entrywise, where
`γ_k = k u / (1 - k u)`.

To replace `|R̂ᵀ| |R̂|` by `A`, summing the columnwise diagonal bound
`∑ᵢ r̂ᵢⱼ² ≤ aⱼⱼ / (1 - γ_(n+1))` (`TauCeti.IsRoundedCholesky.sum_col_sq_le`) under
`(n + 1) u < 1 / 2` (equivalently `γ_(n+1) < 1`) bounds the squared Frobenius norm of `R̂` by
`tr(A) / (1 - γ_(n+1))`, without assuming symmetry of `A`. Since
`‖ΔA‖₂ ≤ ‖ΔA‖_F ≤ (3 γ_(n+1) + γ_(n+1)²) ‖R̂‖_F²` and `tr(A) ≤ n ‖A‖₂`, this yields the normwise
backward error `‖ΔA‖₂ ≤ (3 γ_(n+1) + γ_(n+1)²) n / (1 - γ_(n+1)) · ‖A‖₂`. For `n ≥ 1`, this
sharpens both the hypothesis `n γ_(n+1) < 1` and the denominator `1 - n γ_(n+1)` obtained via
`‖R̂‖₂² ≤ ‖A‖₂ / (1 - n γ_(n+1))` (`TauCeti.IsRoundedCholesky.l2_opNorm_sq_le`).

## Main results

* `TauCeti.IsRoundedCholesky.exists_solve_backwardError`: componentwise backward error
  `|ΔA| ≤ (3 γ_(n+1) + γ_(n+1)²) |R̂ᵀ| |R̂|`.
* `TauCeti.IsRoundedCholesky.frobenius_norm_sq_le`: Frobenius-norm bound
  `‖R̂‖_F² ≤ tr(A) / (1 - γ_(n+1))` from the diagonal of `A`, without symmetry.
* `TauCeti.IsRoundedCholesky.exists_solve_frobenius_norm_le`: Frobenius-norm backward error in
  terms of `tr(A)`.
* `TauCeti.IsRoundedCholesky.l2_opNorm_sq_le`: spectral-norm bound
  `‖R̂‖₂² ≤ ‖A‖₂ / (1 - n γ_(n+1))`.
* `TauCeti.IsRoundedCholesky.exists_solve_norm_le_trace`: spectral-norm backward error in terms of
  `tr(A)`.
* `TauCeti.IsRoundedCholesky.exists_solve_norm_le`: normwise backward error
  `‖ΔA‖₂ ≤ (3 γ_(n+1) + γ_(n+1)²) n / (1 - γ_(n+1)) · ‖A‖₂`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Theorem 10.4 and equations (10.6)–(10.7), p. 206. Theorem 10.4 states the constant `2 γ_(n+1)` in
  place of `3 γ_(n+1) + γ_(n+1)²`, which fails for `n ≥ 6`.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 23.2, p. 176.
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
  have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one (by omega) hn
  have hdiag (i : Fin n) : R i i ≠ 0 := (hrun.diag_pos hu1 i.isLt).ne'
  have hn' : (n : ℝ) * u < 1 := natCast_mul_lt_one_of_le (Nat.le_succ n) hn
  obtain ⟨ΔL, hΔL, -, hΔL'⟩ := hy.exists_backwardError (fun _ _ hij ↦ hR hij) hdiag hn'
  obtain ⟨ΔU, hΔU, -, hΔU'⟩ := hx.exists_backwardError hR hdiag hn'
  have hmono (i : Fin n) : roundingGamma u n ≤ roundingGamma u (n + 1) :=
    roundingGamma_mono (hx.unitRoundoff_nonneg i) (Nat.le_succ n) hn
  obtain ⟨ΔA, hEq, hΔA⟩ := exists_backwardError_of_factors (h.abs_residual_le hA hn) hΔL
    (fun i j ↦ (hΔL' i j).trans (mul_le_mul_of_nonneg_right (hmono i) (abs_nonneg _)))
    hΔU (fun i j ↦ (hΔU' i j).trans (mul_le_mul_of_nonneg_right (hmono i) (abs_nonneg _)))
  exact ⟨ΔA, hEq, fun i j ↦ (hΔA i j).trans_eq (by ring)⟩

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- **Frobenius-norm bound for a computed Cholesky factor.** For `(n + 1) u < 1 / 2`, the squared
Frobenius norm of `R` is at most `tr(A) / (1 - γ_(n+1))`, without assuming symmetry of `A`. -/
theorem IsRoundedCholesky.frobenius_norm_sq_le (h : IsRoundedCholesky rnd u A R)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) :
    ‖R‖ ^ 2 ≤ A.trace / (1 - roundingGamma u (n + 1)) := by
  rw [frobenius_norm_sq_eq_sum_norm_sq, Finset.sum_comm, Matrix.trace, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [Real.norm_eq_abs, sq_abs, diag_apply] using h.sum_col_sq_le hn j

/-- **Frobenius-norm backward error of the Cholesky solution.** For a symmetric matrix `A` and
`(n + 1) u < 1 / 2`, solving `A x = b` via a computed Cholesky factor `R` and the two
substitutions gives `(A + ΔA) x = b` with
`‖ΔA‖_F ≤ (3 γ_(n+1) + γ_(n+1)²) / (1 - γ_(n+1)) · tr(A)`. -/
theorem IsRoundedCholesky.exists_solve_frobenius_norm_le (h : IsRoundedCholesky rnd u A R)
    (hA : A.IsSymm) (hy : IsRoundedForwardSubstitution rnd u Rᵀ b y)
    (hx : IsRoundedBackSubstitution rnd u R y x) (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) :
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, (A + ΔA) *ᵥ x = b ∧
      ‖ΔA‖ ≤ (3 * roundingGamma u (n + 1) + roundingGamma u (n + 1) ^ 2) /
        (1 - roundingGamma u (n + 1)) * A.trace := by
  obtain ⟨ΔA, hEq, hΔA⟩ := h.exists_solve_backwardError hA hy hx (by linarith)
  refine ⟨ΔA, hEq, ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp [Subsingleton.elim ΔA 0]
  have hγ : 0 ≤ roundingGamma u (n + 1) :=
    roundingGamma_nonneg (hx.unitRoundoff_nonneg ⟨0, hn0⟩) (by linarith)
  calc ‖ΔA‖ ≤ (3 * roundingGamma u (n + 1) + roundingGamma u (n + 1) ^ 2) * ‖R‖ ^ 2 := by
        simpa only [frobenius_norm_transpose, mul_assoc, ← sq] using
          frobenius_norm_le_of_abs_le_mul_map_abs (fun _ _ ↦ by positivity) hΔA
    _ ≤ (3 * roundingGamma u (n + 1) + roundingGamma u (n + 1) ^ 2) *
          (A.trace / (1 - roundingGamma u (n + 1))) :=
        mul_le_mul_of_nonneg_left (h.frobenius_norm_sq_le hn) (by positivity)
    _ = _ := by ring

end FrobeniusNorm

section L2Norm

open scoped Matrix.Norms.L2Operator

/-- **Spectral-norm bound for a computed Cholesky factor.** For a symmetric matrix `A`,
`(n + 1) u < 1` and `n γ_(n+1) < 1`, a computed Cholesky factor `R` satisfies
`‖R‖₂² ≤ ‖A‖₂ / (1 - n γ_(n+1))`. -/
theorem IsRoundedCholesky.l2_opNorm_sq_le (h : IsRoundedCholesky rnd u A R) (hA : A.IsSymm)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1) (hnγ : (n : ℝ) * roundingGamma u (n + 1) < 1) :
    ‖R‖ ^ 2 ≤ ‖A‖ / (1 - n * roundingGamma u (n + 1)) := by
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp [Subsingleton.elim R 0]
  have hγ : 0 ≤ roundingGamma u (n + 1) :=
    roundingGamma_nonneg (h.unitRoundoff_nonneg ⟨0, hn0⟩) hn
  have hF : (open scoped Matrix.Norms.Frobenius in ‖R‖) ^ 2 ≤ n * ‖R‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_sq]
    simpa using R.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq
  have hFrob : (open scoped Matrix.Norms.Frobenius in ‖Rᵀ * R - A‖) ≤
      roundingGamma u (n + 1) * (open scoped Matrix.Norms.Frobenius in ‖R‖) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    simpa only [frobenius_norm_transpose, mul_assoc, ← sq] using
      frobenius_norm_le_of_abs_le_mul_map_abs (M := Rᵀ * R - A) (fun _ _ ↦ hγ)
        (h.abs_residual_le hA hn)
  have hE : ‖Rᵀ * R - A‖ ≤ roundingGamma u (n + 1) * (n * ‖R‖ ^ 2) :=
    (l2_opNorm_le_frobenius_norm _).trans (hFrob.trans (mul_le_mul_of_nonneg_left hF hγ))
  have hRR : ‖R‖ ^ 2 = ‖Rᵀ * R‖ := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial]
  rw [le_div_iff₀ (sub_pos.2 hnγ)]
  nlinarith [norm_le_norm_add_norm_sub' (Rᵀ * R) A]

/-- **Spectral-norm backward error of the Cholesky solution in terms of the trace.** For a
symmetric matrix `A` and `(n + 1) u < 1 / 2`, solving `A x = b` via a computed Cholesky factor
`R` and the two substitutions gives `(A + ΔA) x = b` with
`‖ΔA‖₂ ≤ (3 γ_(n+1) + γ_(n+1)²) / (1 - γ_(n+1)) · tr(A)`. -/
theorem IsRoundedCholesky.exists_solve_norm_le_trace (h : IsRoundedCholesky rnd u A R)
    (hA : A.IsSymm) (hy : IsRoundedForwardSubstitution rnd u Rᵀ b y)
    (hx : IsRoundedBackSubstitution rnd u R y x) (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) :
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, (A + ΔA) *ᵥ x = b ∧
      ‖ΔA‖ ≤ (3 * roundingGamma u (n + 1) + roundingGamma u (n + 1) ^ 2) /
        (1 - roundingGamma u (n + 1)) * A.trace := by
  obtain ⟨ΔA, hEq, hΔA⟩ := h.exists_solve_frobenius_norm_le hA hy hx hn
  exact ⟨ΔA, hEq, (l2_opNorm_le_frobenius_norm ΔA).trans hΔA⟩

/-- **Normwise backward error of the Cholesky solution.** For a symmetric matrix `A` and
`(n + 1) u < 1 / 2`, solving `A x = b` via a computed Cholesky factor `R` and the two
substitutions gives `(A + ΔA) x = b` with
`‖ΔA‖₂ ≤ (3 γ_(n+1) + γ_(n+1)²) n / (1 - γ_(n+1)) · ‖A‖₂`. -/
theorem IsRoundedCholesky.exists_solve_norm_le (h : IsRoundedCholesky rnd u A R) (hA : A.IsSymm)
    (hy : IsRoundedForwardSubstitution rnd u Rᵀ b y) (hx : IsRoundedBackSubstitution rnd u R y x)
    (hn : ((n + 1 : ℕ) : ℝ) * u < 1 / 2) :
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, (A + ΔA) *ᵥ x = b ∧
      ‖ΔA‖ ≤ (3 * roundingGamma u (n + 1) + roundingGamma u (n + 1) ^ 2) * n /
        (1 - roundingGamma u (n + 1)) * ‖A‖ := by
  obtain ⟨ΔA, hEq, hΔA⟩ := h.exists_solve_norm_le_trace hA hy hx hn
  refine ⟨ΔA, hEq, hΔA.trans ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp
  have hγ : 0 ≤ roundingGamma u (n + 1) :=
    roundingGamma_nonneg (hx.unitRoundoff_nonneg ⟨0, hn0⟩) (by linarith)
  have hpos : 0 < 1 - roundingGamma u (n + 1) := sub_pos.2 (roundingGamma_lt_one hn)
  have htr : A.trace ≤ (n : ℝ) * ‖A‖ :=
    (Real.le_norm_self _).trans (by simpa using norm_trace_le_card_mul_l2_opNorm A)
  calc (3 * roundingGamma u (n + 1) + roundingGamma u (n + 1) ^ 2) /
          (1 - roundingGamma u (n + 1)) * A.trace
      ≤ (3 * roundingGamma u (n + 1) + roundingGamma u (n + 1) ^ 2) /
          (1 - roundingGamma u (n + 1)) * ((n : ℝ) * ‖A‖) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = _ := by ring

end L2Norm

section Sharpness

/-- Exact forward substitution for the identity matrix at any `0 ≤ u`. -/
private theorem isRoundedForwardSubstitution_one_id (hu : 0 ≤ u) (b : Fin n → ℝ) :
    IsRoundedForwardSubstitution id u (1 : Matrix (Fin n) (Fin n) ℝ) b b := by
  rw [isRoundedForwardSubstitution_iff]
  intro i
  rw [isComputedResidualQuotient_iff]
  refine ⟨b i, ?_, by simpa using hasRelativeError_self hu⟩
  have hsum : ∑ j : Fin i, (1 : Matrix (Fin n) (Fin n) ℝ) i (Fin.castLE i.isLt.le j) *
      b (Fin.castLE i.isLt.le j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hne : i ≠ Fin.castLE i.isLt.le j := fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castLE] at hv
        omega
      simp [Matrix.one_apply_ne hne]
  simpa [hsum] using isComputedResidual_id hu (b i)
    (fun j : Fin i ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i (Fin.castLE i.isLt.le j))
    (fun j ↦ b (Fin.castLE i.isLt.le j))

/-- Exact `1 × 1` computed Cholesky factorization `I = Iᵀ I` at any `0 ≤ u`. -/
private theorem isRoundedCholesky_one_fin1 (hu : 0 ≤ u) :
    IsRoundedCholesky id u (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  rw [isRoundedCholesky_iff, isRoundedCholeskyUpTo_iff]
  refine ⟨fun _ _ hij ↦ Matrix.one_apply_ne hij.ne',
    fun i j hij _ ↦ (hij.not_ge (Subsingleton.elim j i).le).elim,
    fun j _ ↦ ⟨1, ?_, one_pos, by simpa using hasRelativeError_self hu⟩⟩
  simpa using isComputedResidual_id hu (1 : ℝ) (k := (j : ℕ)) (fun p ↦ (1 : Matrix (Fin 1) _ ℝ)
    (Fin.castLE j.isLt.le p) j) (fun p ↦ (1 : Matrix (Fin 1) _ ℝ) (Fin.castLE j.isLt.le p) j)

/-- `1 × 1` back substitution with `U = 1`, `y = ![1]`, and `x = ![1 + δ]` when `|δ| ≤ u`. -/
private theorem isRoundedBackSubstitution_one_fin1 {δ : ℝ} (hδ : |δ| ≤ u) :
    IsRoundedBackSubstitution id u (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] ![1 + δ] := by
  rw [isRoundedBackSubstitution_iff, isRoundedForwardSubstitution_iff]
  intro i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [isComputedResidualQuotient_iff]
  refine ⟨1, ?_, hasRelativeError_iff.mpr ⟨δ, hδ, by simp⟩⟩
  simpa using isComputedResidual_id ((abs_nonneg δ).trans hδ) (1 : ℝ) (k := 0)
    (fun p ↦ ((1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix Fin.rev Fin.rev) 0
      (Fin.castLE (by omega) p)) (fun p ↦ (![1 + δ] ∘ Fin.rev) (Fin.castLE (by omega) p))

/-- Necessity of `A.IsSymm` in `IsRoundedCholesky.exists_solve_backwardError`: Cholesky reads
only the upper triangle of `A`, so for the nonsymmetric matrix `A = !![1, 0; 2, 1]` with `u = 0`,
`R = 1` is an exact rounded Cholesky factor and `y = x = ![1, 0]` are exact triangular solves,
yet no `ΔA` satisfies `(A + ΔA) x = b` with `|ΔA| ≤ 0`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 2, 1]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![1, 0]
    IsRoundedCholesky id 0 A R ∧
      IsRoundedForwardSubstitution id 0 Rᵀ b b ∧
      IsRoundedBackSubstitution id 0 R b b ∧
      ¬ ∃ ΔA : Matrix (Fin 2) (Fin 2) ℝ, (A + ΔA) *ᵥ b = b ∧
        ∀ i j, |ΔA i j| ≤ (3 * roundingGamma 0 3 + roundingGamma 0 3 ^ 2) *
          (Rᵀ.map abs * R.map abs) i j := by
  intro A R b
  have hchol : IsRoundedCholesky id 0 A R := by
    rw [isRoundedCholesky_iff, isRoundedCholeskyUpTo_iff]
    refine ⟨fun _ _ hij ↦ Matrix.one_apply_ne hij.ne', fun i j hij _ ↦ ?_, fun j _ ↦ ?_⟩
    · obtain rfl : i = 0 := Fin.ext (by omega)
      obtain rfl : j = 1 := Fin.ext (by omega)
      rw [isComputedResidualQuotient_iff]
      refine ⟨0, ?_, by simp [R]⟩
      simpa [A, R] using isComputedResidual_id (u := (0 : ℝ)) le_rfl 0 (k := 0)
        (fun p ↦ R (Fin.castLE (by omega) p) 0) (fun p ↦ R (Fin.castLE (by omega) p) 1)
    · fin_cases j
      · refine ⟨1, ?_, one_pos, by simp [R]⟩
        simpa [A, R] using isComputedResidual_id (u := (0 : ℝ)) le_rfl 1 (k := 0)
          (fun p ↦ R (Fin.castLE (by omega) p) 0) (fun p ↦ R (Fin.castLE (by omega) p) 0)
      · refine ⟨1, ?_, one_pos, by simp [R]⟩
        simpa [A, R] using isComputedResidual_id (u := (0 : ℝ)) le_rfl 1 (k := 1)
          (fun p ↦ R (Fin.castLE (by omega) p) 1) (fun p ↦ R (Fin.castLE (by omega) p) 1)
  have hfwd : IsRoundedForwardSubstitution id 0 Rᵀ b b := by
    rw [show Rᵀ = 1 from transpose_one]
    exact isRoundedForwardSubstitution_one_id le_rfl b
  have hbwd : IsRoundedBackSubstitution id 0 R b b := by
    rw [isRoundedBackSubstitution_iff, show R.submatrix Fin.rev Fin.rev = 1 from
      submatrix_one _ Fin.rev_injective]
    exact isRoundedForwardSubstitution_one_id le_rfl (b ∘ Fin.rev)
  refine ⟨hchol, hfwd, hbwd, ?_⟩
  rintro ⟨ΔA, hEq, hΔA⟩
  have h0 : ΔA 1 0 = 0 := by simpa using hΔA 1 0
  have hrow := congrFun hEq 1
  simp [A, b, mulVec, dotProduct, Fin.sum_univ_two, h0] at hrow

/-- Sharpness of `(n + 1) u < 1` in `IsRoundedCholesky.exists_solve_backwardError` at the boundary
`u = 1 / 2` for `n = 1`: `γ₂ = 0` forces `ΔA = 0`, contradicting `(1 + ΔA) (3 / 2) = 1`. -/
example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := ![1]
    let x : Fin 1 → ℝ := ![1 + 1 / 2]
    IsRoundedCholesky id (1 / 2) A A ∧ A.IsSymm ∧
      IsRoundedForwardSubstitution id (1 / 2) Aᵀ b b ∧
      IsRoundedBackSubstitution id (1 / 2) A b x ∧
      ¬ ∃ ΔA : Matrix (Fin 1) (Fin 1) ℝ, (A + ΔA) *ᵥ x = b ∧
        ∀ i j, |ΔA i j| ≤ (3 * roundingGamma (1 / 2) 2 + roundingGamma (1 / 2) 2 ^ 2) *
          (Aᵀ.map abs * A.map abs) i j := by
  intro A b x
  have hγ : roundingGamma (1 / 2) 2 = 0 := by
    rw [roundingGamma_def]
    norm_num
  have hfwd : IsRoundedForwardSubstitution id (1 / 2) Aᵀ b b := by
    rw [show Aᵀ = 1 from transpose_one]
    exact isRoundedForwardSubstitution_one_id (by norm_num) b
  refine ⟨isRoundedCholesky_one_fin1 (by norm_num), isSymm_one, hfwd,
    isRoundedBackSubstitution_one_fin1 (by norm_num), ?_⟩
  rintro ⟨ΔA, hEq, hΔA⟩
  have h0 : ΔA 0 0 = 0 := by
    have h := hΔA 0 0
    rw [hγ] at h
    simpa using h
  have hrow := congrFun hEq 0
  simp [A, b, x, mulVec, dotProduct, h0] at hrow

open scoped Matrix.Norms.L2Operator in
/-- Sharpness of `(n + 1) u < 1 / 2` in `IsRoundedCholesky.exists_solve_norm_le` at the boundary
`u = 1 / 4` for `n = 1`: `γ₂ = 1` makes `1 - γ₂ = 0`, forcing `‖ΔA‖ = 0` and contradicting
`(1 + ΔA) (5 / 4) = 1`. -/
example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := ![1]
    let x : Fin 1 → ℝ := ![1 + 1 / 4]
    IsRoundedCholesky id (1 / 4) A A ∧ A.IsSymm ∧
      IsRoundedForwardSubstitution id (1 / 4) Aᵀ b b ∧
      IsRoundedBackSubstitution id (1 / 4) A b x ∧
      ¬ ∃ ΔA : Matrix (Fin 1) (Fin 1) ℝ, (A + ΔA) *ᵥ x = b ∧
        ‖ΔA‖ ≤ (3 * roundingGamma (1 / 4) 2 + roundingGamma (1 / 4) 2 ^ 2) * (1 : ℕ) /
          (1 - roundingGamma (1 / 4) 2) * ‖A‖ := by
  intro A b x
  have hγ : roundingGamma (1 / 4) 2 = 1 := by
    rw [roundingGamma_def]
    norm_num
  have hfwd : IsRoundedForwardSubstitution id (1 / 4) Aᵀ b b := by
    rw [show Aᵀ = 1 from transpose_one]
    exact isRoundedForwardSubstitution_one_id (by norm_num) b
  refine ⟨isRoundedCholesky_one_fin1 (by norm_num), isSymm_one, hfwd,
    isRoundedBackSubstitution_one_fin1 (by norm_num), ?_⟩
  rintro ⟨ΔA, hEq, hΔA⟩
  have h0 : ΔA = 0 := by
    rw [hγ] at hΔA
    exact norm_le_zero_iff.mp (by simpa using hΔA)
  have hrow := congrFun hEq 0
  simp [A, b, x, mulVec, dotProduct, h0] at hrow

end Sharpness

end TauCeti
