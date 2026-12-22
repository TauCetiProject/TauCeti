/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.EquispacedNode
public import TauCeti.Analysis.Polynomial.LebesgueConstant
import TauCeti.Analysis.Polynomial.EquispacedNode.Lebesgue

/-!
# Lebesgue constants of equally spaced points

The Lebesgue constant `Λ` of the `n + 1` equally spaced points of `[-1, 1]` satisfies
`2 ^ n / (4 n ^ 2) < Λ ≤ 2 ^ n`. For `n ≥ 1` the lower estimate already holds at the midpoint
of the first gap. The upper estimate holds throughout the interval. For `n = 0` the only node
is `-1` and the bounds reduce to `0 < 1 ≤ 1` since division by zero gives zero. The pointwise
estimates come from `TauCeti.Analysis.Polynomial.EquispacedNode.Lebesgue`.

## Main results

* `TauCeti.lt_lebesgueConstant_equispacedNode` gives the strict lower bound on `Λ`.
* `TauCeti.lebesgueConstant_equispacedNode_le` gives the upper bound on `Λ`.

## References

* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally
  spaced points*, J. Approx. Theory 65 (1991), 247–260, Theorem 2, (4.3) for the lower bound.
  For `n ≥ 1` their upper bound is `2 ^ (n + 3) / n`.
-/

public section

namespace TauCeti

open Finset

/-- The Lebesgue constant of the `n + 1` equally spaced points of `[-1, 1]` exceeds
`2 ^ n / (4 n ^ 2)` (Trefethen–Weideman, Theorem 2 for `n ≥ 1`). At `n = 0` this is `0 < 1`. -/
theorem lt_lebesgueConstant_equispacedNode {n : ℕ} :
    (2 : ℝ) ^ n / (4 * n ^ 2) <
      lebesgueConstant (-1) 1 (range (n + 1)) (equispacedNode n) := by
  have hx : -1 + 1 / (n : ℝ) ∈ Set.Icc (-1) 1 :=
    ⟨le_add_of_nonneg_right (Nat.one_div_cast_nonneg n), by
      linarith [Nat.one_sub_one_div_cast_nonneg (α := ℝ) n]⟩
  refine lt_of_lt_of_le ?_ (lebesgueFunction_le_lebesgueConstant hx)
  rw [lebesgueFunction_def]
  exact two_pow_div_lt_sum_abs_eval_basis_equispacedNode n

/-- The Lebesgue constant of the `n + 1` equally spaced points of `[-1, 1]` is at most `2 ^ n`,
with equality for the singleton grid at `n = 0`. -/
theorem lebesgueConstant_equispacedNode_le {n : ℕ} :
    lebesgueConstant (-1) 1 (range (n + 1)) (equispacedNode n) ≤ 2 ^ n := by
  refine (lebesgueConstant_le_iff (by positivity)).2 fun x hx ↦ ?_
  rw [lebesgueFunction_def]
  exact sum_abs_eval_basis_equispacedNode_le n hx

end TauCeti
