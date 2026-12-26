/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Convex
import TauCeti.Probability.Quantile.StopLoss

/-!
# The convex order through lower quantile integrals

For probability measures `μ, ν` on `ℝ`, the convex order `TauCeti.ConvexOrderLE μ ν` holds
exactly when both laws have finite first moment, their means agree, and the lower quantile
integrals are ordered the other way round:
`∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u` for every level `p ∈ [0, 1]`.
The larger law in the convex order is more spread out, so its lower tail is heavier.

The convex order is the increasing convex order together with equality of means, and the
increasing convex order is characterised by the upper quantile integrals
(`TauCeti.increasingConvexOrderLE_iff_quantile`). For a law with finite first moment the lower and
upper quantile integrals at a level `p` add up to the mean
(`MeasureTheory.Measure.setIntegral_Ioo_zero_quantile_add_setIntegral_Ioo_quantile`), so with
equal means the two families of inequalities are the same.

## Main results

* `TauCeti.convexOrderLE_iff_quantile`: the lower quantile integral characterisation of the convex
  order.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 3.A.5, p. 112.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {μ ν : Measure ℝ}

/-- Between laws with finite first moment and equal means, the lower quantile integrals at a level
`p` are ordered one way exactly when the upper quantile integrals at `p` are ordered the other
way. -/
private theorem setIntegral_Ioo_zero_quantile_le_iff [IsZeroOrProbabilityMeasure μ]
    [IsZeroOrProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) (p : ℝ) :
    ∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u ↔
      ∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u := by
  have hμp := μ.setIntegral_Ioo_zero_quantile_add_setIntegral_Ioo_quantile hμ p
  have hνp := ν.setIntegral_Ioo_zero_quantile_add_setIntegral_Ioo_quantile hν p
  constructor <;> intro h <;> linarith

/-- **Lower quantile integral characterisation of the convex order.** Probability measures on `ℝ`
are in the convex order exactly when both have finite first moment, their means agree, and their
lower quantile integrals are ordered the other way round,
`∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u` for every level `p ∈ [0, 1]`. -/
theorem convexOrderLE_iff_quantile [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u := by
  -- The convex order is the increasing convex order together with equality of means.
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, h.integral_id_eq, fun p _ ↦
    (setIntegral_Ioo_zero_quantile_le_iff h.integrable_left h.integrable_right h.integral_id_eq
      p).2 (h.increasingConvexOrderLE.setIntegral_quantile_le p)⟩, ?_⟩
  rintro ⟨hμ, hν, hmean, hq⟩
  have hicx : IncreasingConvexOrderLE μ ν := increasingConvexOrderLE_iff_quantile.2
    ⟨hμ, hν, fun p hp ↦ (setIntegral_Ioo_zero_quantile_le_iff hμ hν hmean p).1 (hq p hp)⟩
  exact convexOrderLE_iff_stopLoss.2 ⟨hμ, hν, hmean, hicx.integral_max_sub_zero_le⟩

end TauCeti
