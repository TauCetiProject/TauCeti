/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import TauCeti.Analysis.Polynomial.LebesgueConstant
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ExtremaInterpolation
import TauCeti.LinearAlgebra.Lagrange

/-!
# The Lebesgue function of the Chebyshev extremal points outside `[-1, 1]`

At the extremal points `cos(jπ/n)`, `j ≤ n`, the Chebyshev polynomial `T_n` takes the values
`(-1)^j`, and the Lagrange basis polynomials `ℓ_j` satisfy `(-1)^j ℓ_j(x) ≥ 0` at every point
`x ≥ 1` (`TauCeti.abs_eval_basis_range_node`). So the Lebesgue function of these points is `T_n` on
`[1, ∞)`. This is why `T_n` grows fastest among the polynomials of degree at most `n` bounded by `1`
at these points.

After an affine change of variable, the extremal points of an interval `[α, β]` with `0 ≤ α < β`
have the Lebesgue function `T_n((β + α)/(β - α))` at `0`. This is the reciprocal of the least value
of `max_{t ∈ [α, β]} |p(t)|` over the polynomials `p` of degree at most `n` with `p(0) = 1`.

## Main results

* `TauCeti.lebesgueFunction_range_node_of_one_le`: the Lebesgue function of the extremal points is
  `T_n` on `[1, ∞)`.
* `TauCeti.lebesgueFunction_range_node_Icc_zero`: the value at `0` for the extremal points of an
  interval `[α, β]` with `0 ≤ α < β`.

## References

* T. J. Rivlin, *The Chebyshev Polynomials*, Wiley, 1974, Chapter 2.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- **The Lebesgue function of the Chebyshev extremal points** `cos(jπ/n)`, `j ≤ n`, is the
Chebyshev polynomial `T_n` on `[1, ∞)`. -/
theorem lebesgueFunction_range_node_of_one_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    lebesgueFunction (range (n + 1)) (Chebyshev.node n) x = (Chebyshev.T ℝ n).eval x := by
  have hdeg : (Chebyshev.T ℝ n).degree < #(range (n + 1)) := by
    rw [Chebyshev.degree_T, Int.natAbs_natCast, card_range]
    exact_mod_cast n.lt_succ_self
  have hsum := Lagrange.sum_aeval_basis_mul_algebraMap_eval
    (Chebyshev.strictAntiOn_node n).injOn hdeg x
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self_apply] at hsum
  rw [lebesgueFunction_def, ← hsum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ n := mem_range_succ_iff.1 hi
  rw [Chebyshev.eval_T_real_node (mem_Iic.2 hi), abs_eval_basis_range_node hi hx]

/-- For `0 ≤ α < β`, the Lebesgue function of the Chebyshev extremal points
`((β + α) - (β - α) cos(jπ/n))/2`, `j ≤ n`, of the interval `[α, β]` is `T_n((β + α)/(β - α))`
at `0`. -/
theorem lebesgueFunction_range_node_Icc_zero {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (n : ℕ) :
    lebesgueFunction (range (n + 1))
        (fun j ↦ ((β + α) - (β - α) * Chebyshev.node n j) / 2) 0 =
      (Chebyshev.T ℝ n).eval ((β + α) / (β - α)) := by
  have h : 0 < β - α := sub_pos.2 hαβ
  rw [← lebesgueFunction_range_node_of_one_le n ((one_le_div h).2 (by linarith))]
  convert lebesgueFunction_mul_add (c := -((β - α) / 2)) (by simpa using h.ne') ((β + α) / 2)
    (range (n + 1)) (Chebyshev.node n) ((β + α) / (β - α)) using 2
  · funext j
    ring
  · field_simp
    ring

end TauCeti
