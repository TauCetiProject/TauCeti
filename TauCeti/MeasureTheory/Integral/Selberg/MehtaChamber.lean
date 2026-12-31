/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Selberg.Exponential
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Mehta's integral on the decreasing chamber

The Gaussian weight and the absolute Vandermonde determinant are permutation invariant,
so each of the `n!` strict orderings contributes equally to Mehta's integral.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal Nat

namespace TauCeti

/-- The Mehta integral over the strictly decreasing chamber multiplied by `n!`. -/
theorem factorial_mul_setLIntegral_mehta_strictAnti {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (n : ℕ) :
    (n ! : ℝ≥0∞) * ∫⁻ x in {x : Fin n → ℝ | StrictAnti x},
        ENNReal.ofReal (Real.exp (-(c / 2 * ∑ i, x i ^ 2)) * |(vandermonde x).det| ^ (2 * γ)) =
      ENNReal.ofReal (c ^ (-(n / 2 + γ * (n * (n - 1) / 2))) * (2 * Real.pi) ^ (n / 2 : ℝ) *
        ∏ j ∈ Finset.range n, Real.Gamma (1 + (j + 1) * γ) / Real.Gamma (1 + γ)) := by
  rw [← lintegral_mehta hc hγ, volume_pi]
  refine (Probability.lintegral_pi_eq_factorial_mul_setLIntegral_setOf_strictAnti measurableSet_lt'
    fun σ x ↦ ?_).symm
  rw [abs_det_vandermonde_comp_perm]
  simp only [Function.comp_apply, Equiv.sum_comp σ fun i ↦ x i ^ 2]

end TauCeti
