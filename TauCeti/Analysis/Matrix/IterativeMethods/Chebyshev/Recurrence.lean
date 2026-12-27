/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.IterationWeight
import TauCeti.Algebra.Polynomial.DivX

/-!
# Three-term Chebyshev iteration

The polynomial definition of `Matrix.chebyshevIterate` can be evaluated without forming
any polynomial in the matrix. Start with a Richardson step, then use the two most recent
iterates and the current residual. No assumption on the matrix is needed.

For a positive interval the weights decrease strictly. The limiting coefficients are the
momentum and step size of Polyak's heavy-ball method.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003,
  §12.3.2, equations (12.6)–(12.9) and Algorithm 12.1, pp. 397–399.
-/

public section

open Polynomial

namespace Matrix

open TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] [Algebra ℝ R]
  (A : Matrix ι ι R) (b x₀ : ι → R) {α β : ℝ}

/-- The first Chebyshev iterate is a Richardson step with step size `2 / (α + β)`. -/
@[simp]
theorem chebyshevIterate_one (hαβ : α ≠ β) :
    chebyshevIterate A b α β 1 x₀ = x₀ + (2 / (α + β)) • (b - A *ᵥ x₀) := by
  have hd (s t : ℝ) : (C s - C t * X).divX = -C t := by
    ext n
    rcases n with _ | n <;> simp [coeff_divX, coeff_C]
  have hs : ((β + α) / (β - α))⁻¹ * (2 / (β - α)) = 2 / (α + β) := by
    -- Only cancel β - α: the sum α + β can vanish.
    rw [inv_div, add_comm β, div_mul_div_comm]
    rw [mul_comm (β - α), mul_div_mul_right _ _ (sub_ne_zero.mpr hαβ.symm)]
  have h : -(chebyshevResidual α β 1).divX = C (2 / (α + β)) := by
    rw [chebyshevResidual_def]
    simp only [Nat.cast_one, Chebyshev.T_one, eval_X, X_comp]
    simp only [divX_C_mul, hd, mul_neg, neg_neg, ← map_mul, hs]
  rw [chebyshevIterate_def, h, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]

/-- **Three-term Chebyshev iteration.** Use the last two iterates and one new residual
to advance the iteration, whether or not the system has a solution. -/
theorem chebyshevIterate_add_two (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    let w := chebyshevIterationWeight α β (k + 1)
    let x := chebyshevIterate A b α β (k + 1) x₀
    chebyshevIterate A b α β (k + 2) x₀ =
      x + (w - 1) • (x - chebyshevIterate A b α β k x₀) +
        (w * (2 / (α + β))) • (b - A *ᵥ x) := by
  let Q (n : ℕ) := -(chebyshevResidual α β n).divX
  let w := chebyshevIterationWeight α β (k + 1)
  have h (n : ℕ) : chebyshevResidual α β n = 1 - Q n * X :=
    (one_sub_neg_divX_mul_X (eval_zero_chebyshevResidual hα hαβ n)).symm
  have hQ : Q (k + 2) = Q (k + 1) + C (w - 1) * (Q (k + 1) - Q k) +
      C (w * (2 / (α + β))) * (1 - X * Q (k + 1)) := by
    have he := chebyshevResidual_add_two hα hαβ k
    dsimp only at he
    rw [h, h, h, map_sub, map_one] at he
    rw [map_sub, map_one, map_mul]
    apply mul_right_cancel₀ (X_ne_zero (R := ℝ))
    linear_combination -he
  dsimp only [Q, w] at hQ
  simp only [chebyshevIterate_def, hQ, map_add, map_sub, map_mul, map_one, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, add_mulVec, sub_mulVec,
    smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add]
  module

end Matrix
