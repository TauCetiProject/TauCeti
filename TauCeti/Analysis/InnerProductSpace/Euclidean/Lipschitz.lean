/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lipschitz maps between Euclidean spaces from coordinate bounds

A map `f : (n → ℝ) → o → ℝ` whose squared coordinate increments are bounded by `ρ` times those of
its input, `∑ p, (f x p - f x' p) ^ 2 ≤ ρ * ∑ q, (x q - x' q) ^ 2`, is `√ρ`-Lipschitz between the
real Euclidean spaces on `n` and `o` (`EuclideanSpace.lipschitzWith_toLp_of_sum_sub_sq_le`). Here
`√ρ = Real.sqrt ρ`, which is `0` for `ρ < 0`.
-/

public section

namespace EuclideanSpace

variable {n o : Type*} [Fintype n] [Fintype o]

/-- A map `f` with `∑ p, (f x p - f x' p) ^ 2 ≤ ρ * ∑ q, (x q - x' q) ^ 2` for all `x` and `x'` is
`√ρ`-Lipschitz between the Euclidean spaces on `n` and `o`, with `√ρ = Real.sqrt ρ`, which is `0`
for `ρ < 0`. -/
theorem lipschitzWith_toLp_of_sum_sub_sq_le {ρ : ℝ} {f : (n → ℝ) → o → ℝ}
    (h : ∀ x x', ∑ p, (f x p - f x' p) ^ 2 ≤ ρ * ∑ q, (x q - x' q) ^ 2) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (f x) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  have h' : ∑ p, (f x p - f x' p) ^ 2 ≤ max ρ 0 * ∑ q, (x q - x' q) ^ 2 :=
    (h x x').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  simp only [EuclideanSpace.dist_eq]
  rw [Real.coe_sqrt, Real.coe_toNNReal', ← Real.sqrt_mul (le_max_right _ _)]
  refine Real.sqrt_le_sqrt ?_
  simpa only [PiLp.toLp_apply, Real.dist_eq, sq_abs] using h'

end EuclideanSpace
