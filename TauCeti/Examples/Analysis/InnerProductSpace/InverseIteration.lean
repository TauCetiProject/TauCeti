/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.InverseIteration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Checks for inverse iteration with a fixed shift

Let `T` be a real operator with an orthonormal eigenbasis and eigenvalues `1, 2, 4`, and shift
by `σ = 11/10` to find the eigenvector of `1`. The shifted eigenvalues are `-1/10, 9/10, 29/10`,
so the best factor is `‖1 - σ‖ / min(‖2 - σ‖, ‖4 - σ‖) = (1/10) / (9/10) = 1/9`:

* `ContinuousLinearMap.norm_starProjection_mul_norm_inverse_pow_apply_sub_le` multiplies the
  tangent by at most `(1/9)ᵏ` after `k` steps;
* `ContinuousLinearMap.sub_mul_norm_starProjection_mul_norm_inverse_apply_sub_le`, with the gap
  `δ = 1` between `1` and the other eigenvalues, gives the same factor
  `(1/10) / (1 - 1/10) = 1/9` for one step.
-/

public section

open Module.End

namespace TauCeti.Examples.InverseIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T : E →L[ℝ] E) (b : OrthonormalBasis (Fin 3) ℝ E)
  (hbd : ∀ i, T (b i) = ![(1 : ℝ), 2, 4] i • b i)
  [(eigenspace (T : E →ₗ[ℝ] E) 1).HasOrthogonalProjection]

include hbd

/-- For eigenvalues `1, 2, 4` and the shift `11/10`, `k` steps of inverse iteration multiply the
tangent of the angle with the eigenspace of `1` by at most `(1/9)ᵏ`. -/
theorem norm_starProjection_mul_norm_inverse_pow_apply_sub_le (x : E) (k : ℕ) :
    ‖(eigenspace (T : E →ₗ[ℝ] E) 1).starProjection x‖ *
        ‖(Ring.inverse (T - (11 / 10 : ℝ) • 1) ^ k) x -
          (eigenspace (T : E →ₗ[ℝ] E) 1).starProjection
            ((Ring.inverse (T - (11 / 10 : ℝ) • 1) ^ k) x)‖ ≤
      (1 / 9) ^ k * ‖x - (eigenspace (T : E →ₗ[ℝ] E) 1).starProjection x‖ *
        ‖(eigenspace (T : E →ₗ[ℝ] E) 1).starProjection
          ((Ring.inverse (T - (11 / 10 : ℝ) • 1) ^ k) x)‖ :=
  ContinuousLinearMap.norm_starProjection_mul_norm_inverse_pow_apply_sub_le T b _ hbd
    (fun i ↦ by fin_cases i <;> norm_num [Real.norm_eq_abs, abs_of_neg, abs_of_pos])
    x k

/-- For eigenvalues `1, 2, 4` and the shift `11/10`, one step of inverse iteration, read through
the gap `δ = 1`, multiplies the tangent of the angle with the eigenspace of `1` by at most
`(1/10) / (9/10) = 1/9`. -/
theorem mul_norm_starProjection_mul_norm_inverse_apply_sub_le (x : E) :
    9 / 10 * ‖(eigenspace (T : E →ₗ[ℝ] E) 1).starProjection x‖ *
        ‖Ring.inverse (T - (11 / 10 : ℝ) • 1) x -
          (eigenspace (T : E →ₗ[ℝ] E) 1).starProjection
            (Ring.inverse (T - (11 / 10 : ℝ) • 1) x)‖ ≤
      1 / 10 * ‖x - (eigenspace (T : E →ₗ[ℝ] E) 1).starProjection x‖ *
        ‖(eigenspace (T : E →ₗ[ℝ] E) 1).starProjection
          (Ring.inverse (T - (11 / 10 : ℝ) • 1) x)‖ := by
  convert ContinuousLinearMap.sub_mul_norm_starProjection_mul_norm_inverse_apply_sub_le T b _
    hbd (lam := 1) (δ := 1) (fun i ↦ by fin_cases i <;> norm_num [Real.norm_eq_abs]) x using 3 <;>
    norm_num [Real.norm_eq_abs, abs_of_neg]

end TauCeti.Examples.InverseIteration
