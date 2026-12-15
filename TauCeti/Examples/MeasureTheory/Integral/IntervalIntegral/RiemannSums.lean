/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums

/-!
# Left Riemann sums on a uniform grid

For `f x = x` on `[0, s]` and the steps `δ = 1/(l + 1)`, the left Riemann sums
`δ ∑_{i < ⌊s/δ⌋} i δ` converge to `∫₀ˢ x dx = s² / 2`
(`ContinuousOn.tendsto_smul_sum_range_floor`).
-/

open Filter Set Topology

example {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun l : ℕ ↦ (1 / (l + 1 : ℝ)) •
      ∑ i ∈ Finset.range ⌊s / (1 / (l + 1 : ℝ))⌋₊, (i * (1 / (l + 1 : ℝ)))) atTop
      (𝓝 (s ^ 2 / 2)) := by
  have h := continuousOn_id.tendsto_smul_sum_range_floor hs (l := atTop)
    (δ := fun l : ℕ ↦ 1 / (l + 1 : ℝ)) (Eventually.of_forall fun l ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [id_eq, integral_id, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] using h
