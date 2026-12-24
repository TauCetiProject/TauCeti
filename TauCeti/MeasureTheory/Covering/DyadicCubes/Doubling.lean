/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# Dyadic cubes and doubling measures

Let `𝒟` be a dyadic system with parameters `δ`, `c₀` and `C₀`. The cube of level `k` with centre `z`
contains `B(z, c₀ δᵏ)` and lies in `B(z, C₀ δᵏ)`, so for a doubling measure the cube and its outer
ball have comparable measure.

## Main results

* `TauCeti.IsDoubling.measure_ball_le_mul_measure_cube`: if `ν` is doubling with constant `D`, the
  outer ball of a cube has at most `D (C₀ / c₀) ^ (log₂ D)` times the measure of the cube.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628.
-/

public section

namespace TauCeti

open MeasureTheory Metric
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}

/-- **A cube and its outer ball have comparable measure.** If `ν` is doubling with constant `D`,
the ball `B(z, C₀ δ ^ k)` around a cube of level `k` with centre `z` has at most
`D (C₀ / c₀) ^ (log₂ D)` times the measure of the cube. -/
theorem IsDoubling.measure_ball_le_mul_measure_cube {D : ℝ≥0}
    (hD : IsDoubling ν D) (𝒟 : DyadicSystem X μ) (k : ℤ) (z : 𝒟.centers k) :
    ν (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) ≤
      ENNReal.ofReal ((D : ℝ) * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D) * ν (𝒟.cube k z) := by
  have hδk : 0 < 𝒟.δ ^ k := 𝒟.δ_zpow_pos k
  have h := hD.measure_ball_le_mul_div_rpow_logb_mul z.val (mul_pos 𝒟.c₀_pos hδk)
    (mul_le_mul_of_nonneg_right 𝒟.c₀_le_C₀ hδk.le)
  rw [mul_div_mul_right _ _ hδk.ne'] at h
  exact h.trans (by gcongr; exact 𝒟.ball_subset_cube k z)

end TauCeti
