/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.HestenesStiefel
public import TauCeti.Examples.Analysis.Matrix.IterativeMethods.ConjugateGradient
import Mathlib.Tactic.NormNum

/-!
# Checks for the Hestenes–Stiefel recurrence

The states `(x, r, p)` of the recurrence `Matrix.hsIterate` for the system `A x = b` with
`A = diag(1, 2)`, `b = (1, 1)` and starting vector `x₀ = 0`, computed from the recurrence itself:

* the start is `(0, (1, 1), (1, 1))`, with step size `γ₀ = 2/3`;
* the first step gives `x₁ = (2/3, 2/3)`, `r₁ = (1/3, -1/3)` and `p₁ = (4/9, -2/9)`, with step size
  `γ₁ = 3/4`;
* the second step gives the solution `x₂ = A⁻¹ b = (1, 1/2)` with residual and direction zero, and
  the state does not change after that;
* the squared energy norm of the error drops by `γ₀ r₀* r₀ = 4/3` and `γ₁ r₁* r₁ = 1/6`.

The iterates are those that `TauCeti.Examples.ConjugateGradient.iterates` finds by minimisation.

## References

* M. R. Hestenes, E. Stiefel, *Methods of conjugate gradients for solving linear systems*,
  J. Res. Nat. Bur. Standards 49 (1952), 409–436.
-/

public section

open Matrix

namespace TauCeti.Examples.HestenesStiefel

/-- The first step size is `2/3`. -/
theorem hsStepSize_zero :
    hsStepSize (diagonal ![(1 : ℝ), 2]) (hsIterate (diagonal ![1, 2]) ![1, 1] 0 0) = 2 / 3 := by
  simp [hsStepSize_def, dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  norm_num

/-- The state after one step is `((2/3, 2/3), (1/3, -1/3), (4/9, -2/9))`. -/
theorem hsIterate_one : hsIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 1 =
    (![2 / 3, 2 / 3], ![1 / 3, -1 / 3], ![4 / 9, -2 / 9]) := by
  have h1 : (hsIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 1).1 = ![2 / 3, 2 / 3] := by
    rw [hsIterate_succ, fst_hsStep, hsStepSize_zero]
    ext i
    fin_cases i <;> simp
  have h2 : (hsIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 1).2.1 = ![1 / 3, -1 / 3] := by
    rw [residual_hsIterate, h1, ConjugateGradient.residual_one]
  refine Prod.ext h1 (Prod.ext h2 ?_)
  rw [hsIterate_succ, direction_hsStep, ← hsIterate_succ, h2]
  ext i
  fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two]

/-- The second step size is `3/4`. -/
theorem hsStepSize_one :
    hsStepSize (diagonal ![(1 : ℝ), 2]) (hsIterate (diagonal ![1, 2]) ![1, 1] 0 1) = 3 / 4 := by
  rw [hsIterate_one, hsStepSize_def]
  norm_num [dotProduct, Fin.sum_univ_two, mulVec_diagonal]

/-- From the second step on, the state is `((1, 1/2), 0, 0)`: the solution is reached and the
recurrence no longer moves. -/
theorem hsIterate_add_two (k : ℕ) :
    hsIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 (k + 2) = (![1, 1 / 2], 0, 0) := by
  induction k with
  | zero =>
    have h1 : (hsIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 (0 + 2)).1 = ![1, 1 / 2] := by
      rw [hsIterate_succ, fst_hsStep, hsStepSize_one, hsIterate_one]
      ext i
      fin_cases i <;> norm_num
    have h2 : (hsIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 (0 + 2)).2.1 = 0 := by
      rw [residual_hsIterate, h1]
      ext i
      fin_cases i <;> norm_num [mulVec_diagonal]
    refine Prod.ext h1 (Prod.ext h2 ?_)
    rw [hsIterate_succ, direction_hsStep, ← hsIterate_succ, h2]
    simp
  | succ k ih => rw [Nat.add_right_comm, hsIterate_succ, ih, hsStep_mk_zero_zero]

/-- The recurrence and the minimisation give the same iterates. -/
theorem fst_hsIterate_eq_iterates (k : ℕ) :
    (hsIterate (diagonal ![(1 : ℝ), 2]) ![1, 1] 0 k).1 = ConjugateGradient.iterates k :=
  ((isCGIterate_iff_eq_fst_hsIterate ConjugateGradient.posDef_diagonal).1
    (ConjugateGradient.isCGIterate_iterates k)).symm

/-- The first step lowers the squared energy norm of the error by `γ₀ r₀* r₀ = 4/3`. -/
theorem energyNorm_sq_sub_sq_zero :
    energyNorm (diagonal ![(1 : ℝ), 2]) (0 - ![1, 1 / 2]) ^ 2 -
      energyNorm (diagonal ![(1 : ℝ), 2]) (![2 / 3, 2 / 3] - ![1, 1 / 2]) ^ 2 = 4 / 3 := by
  have h := energyNorm_fst_hsIterate_sq_sub_sq ConjugateGradient.posDef_diagonal ![1, 1] 0 0
  rw [hsStepSize_zero, ConjugateGradient.inv_mulVec, hsIterate_one, hsIterate_zero] at h
  rw [h]
  norm_num [dotProduct, Fin.sum_univ_two]

/-- The squared energy norm of the error of the first iterate is `1/6`. This equals the drop
`γ₁ r₁* r₁` of the second step, which reaches the solution. -/
theorem energyNorm_sq_one :
    energyNorm (diagonal ![(1 : ℝ), 2]) (![2 / 3, 2 / 3] - ![1, 1 / 2]) ^ 2 = 1 / 6 := by
  have h := energyNorm_fst_hsIterate_sq_sub_sq ConjugateGradient.posDef_diagonal ![1, 1] 0 1
  rw [hsStepSize_one, ConjugateGradient.inv_mulVec, hsIterate_add_two 0, hsIterate_one, sub_self,
    energyNorm_zero, zero_pow two_ne_zero, sub_zero] at h
  rw [h]
  norm_num [dotProduct, Fin.sum_univ_two]

end TauCeti.Examples.HestenesStiefel
