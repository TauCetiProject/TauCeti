/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Real.Sqrt
import Mathlib.Algebra.Field.GeomSum

/-!
# Dyadic sums of products of square roots

Summing the constants from two large sieve estimates over successive dyadic bands gives
three contributions. The growing and decaying terms sum geometrically, while the mixed
terms contribute once per band.

See K. S. Kedlaya, *Notes on analytic number theory*, §18.1, proof of Theorem 18.3
after (18.1.2). We retain the number of bands in the mixed terms.
-/

public section

open Finset

namespace Real

/-- Sum the products of the two square-root factors at scales `P = 2^i R`, with weight
`1 / P`. The constant `8` comes from the large sieve with upper cutoff `2 P`. -/
theorem sum_range_sqrt_add_mul_sq_mul_sqrt_add_mul_sq_div_le {R : ℝ} (hR : 0 < R)
    (H K : ℝ) (J : ℕ) :
    ∑ i ∈ range J, √(H + 8 * (2 ^ i * R) ^ 2) * √(K + 8 * (2 ^ i * R) ^ 2) /
      (2 ^ i * R) ≤
      9 * R * (2 ^ J - 1) + 3 * J * (√H + √K) +
        2 / R * (1 - (1 / 2) ^ J) * √H * √K := by
  have bound (X P : ℝ) (hP : 0 < P) : √(X + 8 * P ^ 2) ≤ √X + 3 * P := by
    refine (sqrt_add_le_add_sqrt _ _).trans (add_le_add_right ?_ _)
    exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg P]⟩
  calc
    _ ≤ ∑ i ∈ range J, (9 * R * 2 ^ i + 3 * (√H + √K) +
          √H * √K / R * (1 / 2) ^ i) := by
      refine sum_le_sum fun i _ ↦ ?_
      have hp : 0 < 2 ^ i * R := by positivity
      refine (div_le_div_of_nonneg_right
        (mul_le_mul (bound H _ hp) (bound K _ hp) (by positivity) (by positivity))
        hp.le).trans_eq ?_
      rw [one_div, inv_pow]
      field_simp
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum]
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1),
        geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring

end Real
