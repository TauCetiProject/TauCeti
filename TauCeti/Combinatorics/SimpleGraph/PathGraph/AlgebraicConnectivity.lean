/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# The discrete Wirtinger inequality

The algebraic connectivity of the path `Pₙ` with `n ≥ 2` is `2 - 2 cos (π / n)`
(`SimpleGraph.algebraicConnectivity_pathGraph`). Through the variational characterisation of the
algebraic connectivity this gives the discrete Wirtinger inequality.

## Main results

* `TauCeti.two_mul_one_sub_cos_mul_sum_sq_le_sum_sq_sub`: the discrete Wirtinger
  inequality: `2 (1 - cos (π / (m + 1))) ∑ x² ≤ ∑ (xₖ₊₁ - xₖ)²` for `m + 1` real numbers with
  sum `0`.

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973), 298–305.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4.
-/

public section

open Finset Matrix Real

/-- **The discrete Wirtinger inequality.** For `m + 1` real numbers `x₀, …, xₘ` with sum `0`,
`2 (1 - cos (π / (m + 1))) ∑ xₖ² ≤ ∑ (xₖ₊₁ - xₖ)²`. -/
theorem TauCeti.two_mul_one_sub_cos_mul_sum_sq_le_sum_sq_sub {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : ∑ k, x k = 0) :
    2 * (1 - cos (π / (m + 1))) * ∑ k, x k ^ 2 ≤
      ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp_all
  have hsq : ∑ k, x k ^ 2 = x ⬝ᵥ x := by simp only [dotProduct, sq]
  have hxx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  rw [hsq, ← SimpleGraph.dotProduct_mulVec_lapMatrix_pathGraph]
  refine le_trans ?_
    ((SimpleGraph.pathGraph (m + 1)).algebraicConnectivity_mul_dotProduct_self_le hx)
  gcongr
  rw [SimpleGraph.algebraicConnectivity_pathGraph (by omega)]
  push_cast
  linarith
