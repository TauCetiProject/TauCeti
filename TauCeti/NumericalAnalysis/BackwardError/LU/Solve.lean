/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GrowthFactor
public import TauCeti.NumericalAnalysis.BackwardError.LU.Basic
public import TauCeti.NumericalAnalysis.BackwardError.Triangular
import TauCeti.Analysis.Matrix.Normed

/-!
# Backward error of the solution of a linear system by LU factorization

A square system `A x = b` is solved in floating-point arithmetic by computing LU factors `L̂`, `Û`
of `A` (`TauCeti.IsRoundedLU`), then solving `L̂ y = b` by forward substitution without divisions
(`TauCeti.IsRoundedUnitForwardSubstitution`) and `Û x = y` by back substitution
(`TauCeti.IsRoundedBackSubstitution`), every inner sum being evaluated in any order. If the
diagonal of `Û` has no zero and `n u < 1`, the computed `x̂` solves a nearby system exactly:
`(A + ΔA) x̂ = b` with `|ΔA| ≤ (3 γₙ + γₙ²) |L̂| |Û|` entrywise, where `γₙ = n u / (1 - n u)`.

The right side involves the computed factors. It is replaced by a bound in terms of `A` in two
cases: for nonnegative factors, where the solution has a small componentwise relative backward
error, and for factors with `|l̂ᵢⱼ| ≤ 1` and `|ûᵢⱼ| ≤ ρ max |aₖₗ|`, where it has a small normwise
backward error as long as `ρ` is moderate.

For Gaussian elimination with row interchanges, the results apply to the row-permuted matrix and
right-hand side, as `TauCeti.IsRoundedLU` does.

## Main results

* `TauCeti.IsRoundedLU.exists_solve_backwardError`: `|ΔA| ≤ (3 γₙ + γₙ²) |L̂| |Û|`.
* `TauCeti.IsRoundedLU.exists_solve_backwardError_of_nonneg`: for nonnegative factors and
  `n u < 1/2`, `|ΔA| ≤ (3 γₙ + γₙ²) / (1 - γₙ) · |A|`.
* `TauCeti.IsRoundedLU.exists_solve_norm_le`: if `|l̂ᵢⱼ| ≤ 1` and `|ûᵢⱼ| ≤ ρ max |aₖₗ|`, then
  `‖ΔA‖∞ ≤ n² (3 γₙ + γₙ²) ρ ‖A‖∞`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Theorem 9.4 and its proof, pp. 175–176, and (9.8), p. 176. Theorem 9.4 states the constant
  `2 γₙ` in place of `3 γₙ + γₙ²`; its proof applies the row bound of the perturbation of `Û` to
  the rows of the product `L̂ Û`.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 22.2, p. 165 (the
  normwise bound, in `O(ε)` form).
-/

public section

noncomputable section

namespace TauCeti

open Matrix

variable {rnd : ℝ → ℝ} {u : ℝ} {n : ℕ} {A L U : Matrix (Fin n) (Fin n) ℝ} {b y x : Fin n → ℝ}

/-- **Solution of a linear system by LU factorization.** Let `L`, `U` be computed LU factors of a
square matrix `A`, let `y` be computed from `L y = b` by forward substitution and `x` from
`U x = y` by back substitution. If the diagonal of `U` has no zero and `n u < 1`, then
`(A + ΔA) x = b` for some `ΔA` with `|ΔA| ≤ (3 γₙ + γₙ²) |L| |U|` entrywise. -/
theorem IsRoundedLU.exists_solve_backwardError (h : IsRoundedLU rnd u le_rfl A L U)
    (hy : IsRoundedUnitForwardSubstitution rnd u L b y)
    (hx : IsRoundedBackSubstitution rnd u U y x) (hdiag : ∀ j, U j j ≠ 0)
    (hn : (n : ℝ) * u < 1) :
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, (A + ΔA) *ᵥ x = b ∧
      ∀ i j, |ΔA i j| ≤
        (3 * roundingGamma u n + roundingGamma u n ^ 2) * (L.map abs * U.map abs) i j := by
  obtain ⟨hL0, hL1, hU, -⟩ := isRoundedLU_iff.1 h
  obtain ⟨ΔL, hΔL, hΔL'⟩ :=
    hy.exists_backwardError (fun i j hij ↦ hL0 i j hij) (fun i ↦ hL1 i i rfl) hn
  obtain ⟨ΔU, hΔU, -, hΔU'⟩ := hx.exists_backwardError hU hdiag hn
  obtain ⟨ΔA, hA, hΔA⟩ := exists_backwardError_of_factors
    (fun i j ↦ h.abs_residual_le (fun _ j _ ↦ hdiag j) (hx.unitRoundoff_nonneg i) hn i j)
    hΔL (fun i j ↦ (hΔL' i j).trans (mul_le_mul_of_nonneg_right
      (roundingGamma_mono (hx.unitRoundoff_nonneg i) i.isLt.le hn) (abs_nonneg _))) hΔU hΔU'
  exact ⟨ΔA, hA, fun i j ↦ (hΔA i j).trans_eq (by ring)⟩

/-- **Componentwise relative backward error for nonnegative factors.** If the computed LU factors
of `A` are nonnegative, the diagonal of `U` has no zero and `n u < 1/2`, then the solution `x` of
`A x = b` computed by the two substitutions satisfies `(A + ΔA) x = b` for some `ΔA` with
`|ΔA| ≤ (3 γₙ + γₙ²) / (1 - γₙ) · |A|` entrywise. -/
theorem IsRoundedLU.exists_solve_backwardError_of_nonneg (h : IsRoundedLU rnd u le_rfl A L U)
    (hy : IsRoundedUnitForwardSubstitution rnd u L b y)
    (hx : IsRoundedBackSubstitution rnd u U y x) (hdiag : ∀ j, U j j ≠ 0)
    (hL : ∀ i j, 0 ≤ L i j) (hU : ∀ i j, 0 ≤ U i j) (hn : (n : ℝ) * u < 1 / 2) :
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, (A + ΔA) *ᵥ x = b ∧
      ∀ i j, |ΔA i j| ≤
        (3 * roundingGamma u n + roundingGamma u n ^ 2) / (1 - roundingGamma u n) * |A i j| := by
  obtain ⟨ΔA, hA, hΔA⟩ := h.exists_solve_backwardError hy hx hdiag (by linarith)
  refine ⟨ΔA, hA, fun i j ↦ (hΔA i j).trans ?_⟩
  have hu := hx.unitRoundoff_nonneg i
  have hγ : 0 ≤ roundingGamma u n := roundingGamma_nonneg hu (by linarith)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  exact h.abs_mul_abs_le (fun _ j _ ↦ hdiag j) hL hU hu hn i j

section Norm

open scoped Matrix.Norms.Operator

/-- **Normwise stability and the growth factor.** Let the computed LU factors of `A` satisfy
`|lᵢⱼ| ≤ 1` and `|uᵢⱼ| ≤ ρ maxₖₗ |aₖₗ|`, let the diagonal of `U` have no zero and `n u < 1`. Then
the solution `x` of `A x = b` computed by the two substitutions satisfies `(A + ΔA) x = b` for
some `ΔA` with `‖ΔA‖∞ ≤ n² (3 γₙ + γₙ²) ρ ‖A‖∞`, in the operator norm of the maximum norm. -/
theorem IsRoundedLU.exists_solve_norm_le {ρ : ℝ} (h : IsRoundedLU rnd u le_rfl A L U)
    (hy : IsRoundedUnitForwardSubstitution rnd u L b y)
    (hx : IsRoundedBackSubstitution rnd u U y x) (hdiag : ∀ j, U j j ≠ 0)
    (hn : (n : ℝ) * u < 1) (hL : ∀ i j, |L i j| ≤ 1) (hU : ∀ i j, |U i j| ≤ ρ * entryMax A) :
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, (A + ΔA) *ᵥ x = b ∧
      ‖ΔA‖ ≤ n ^ 2 * (3 * roundingGamma u n + roundingGamma u n ^ 2) * ρ * ‖A‖ := by
  obtain ⟨ΔA, hA, hΔA⟩ := h.exists_solve_backwardError hy hx hdiag hn
  refine ⟨ΔA, hA, ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp [Subsingleton.elim ΔA 0]
  have hγ : 0 ≤ roundingGamma u n := roundingGamma_nonneg (hx.unitRoundoff_nonneg ⟨0, hn0⟩) hn
  have hmax : (entryMax A : ℝ) ≤ ‖A‖ :=
    entryMax_le_iff.2 fun i j ↦ norm_apply_le_linfty_opNorm A i j
  -- the pivot `u₀₀ ≠ 0` forces `ρ` and `maxₖₗ |aₖₗ|` to be positive
  have hρ : 0 < ρ := pos_of_mul_pos_left
    ((abs_pos.2 (hdiag ⟨0, hn0⟩)).trans_le (hU _ _)) (NNReal.coe_nonneg _)
  have hprod (i j : Fin n) : (L.map abs * U.map abs) i j ≤ n * (ρ * ‖A‖) := by
    simp only [Matrix.mul_apply, Matrix.map_apply]
    calc ∑ p, |L i p| * |U p j| ≤ ∑ _p : Fin n, ρ * ‖A‖ := Finset.sum_le_sum fun p _ ↦
          (mul_le_of_le_one_left (abs_nonneg _) (hL i p)).trans ((hU p j).trans (by gcongr))
      _ = n * (ρ * ‖A‖) := by simp
  refine (linfty_opNorm_le_card_mul_of_norm_apply_le
    (c := (3 * roundingGamma u n + roundingGamma u n ^ 2) * (n * (ρ * ‖A‖))) (by positivity)
    fun i j ↦ (hΔA i j).trans (by gcongr; exact hprod i j)).trans_eq ?_
  rw [Fintype.card_fin]
  ring

end Norm

end TauCeti
