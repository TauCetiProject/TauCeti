/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Convex
public import TauCeti.Probability.StochasticOrder.IncreasingConvex
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.StopLoss

/-!
# The Karlin–Novikoff cut criterion

Let `μ, ν` be probability measures on `ℝ` with finite first moment and `∫ x dμ ≤ ∫ x dν`. If the
distribution functions cross once, `cdf μ ≤ cdf ν` below a point `c` and `cdf ν ≤ cdf μ` from `c`
on, then `μ` is below `ν` in the increasing convex order; with equal means, `μ` is below `ν` in
the convex order. In words: `ν` puts more mass far out on both sides, and its mean is at least
that of `μ`.

Both follow from the stop-loss characterisations. From `c` on, the tails of `ν` dominate those of
`μ`, so the stop-loss transforms are ordered by comparing tails
(`TauCeti.integral_max_sub_zero_le_of_forall_measure_Ioi_le`). Below `c`, the stop-loss transform
is the mean minus `t` plus the put transform `∫ (t - x)⁺`
(`TauCeti.integral_max_sub_zero_eq_integral_id_sub_add`); the put transforms are ordered by
comparing distribution functions (`TauCeti.integral_max_sub_zero_le_of_forall_measure_Iic_le`),
and so are the means.

## Main results

* `TauCeti.increasingConvexOrderLE_of_cdf_crossing`: the Karlin–Novikoff cut criterion for the
  increasing convex order.
* `TauCeti.convexOrderLE_of_cdf_crossing`: the cut criterion for the convex order, for laws with
  equal means.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 3.A.44, (3.A.59),
  p. 133, and Theorem 4.A.22, p. 194.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **The Karlin–Novikoff cut criterion.** Let `μ, ν` be probability measures on `ℝ` with finite
first moment and `∫ x dμ ≤ ∫ x dν`. If `cdf μ ≤ cdf ν` below `c` and `cdf ν ≤ cdf μ` from `c` on,
then `μ` is below `ν` in the increasing convex order. -/
theorem increasingConvexOrderLE_of_cdf_crossing (hμ : Integrable id μ) (hν : Integrable id ν)
    (hmean : ∫ x, x ∂μ ≤ ∫ x, x ∂ν) (c : ℝ) (hleft : ∀ x < c, cdf μ x ≤ cdf ν x)
    (hright : ∀ x, c ≤ x → cdf ν x ≤ cdf μ x) : IncreasingConvexOrderLE μ ν := by
  refine increasingConvexOrderLE_iff_stopLoss.2 ⟨hμ, hν, fun t ↦ ?_⟩
  rcases le_or_gt c t with hct | htc
  · -- From `c` on, the tails of `ν` dominate those of `μ`.
    refine integral_max_sub_zero_le_of_forall_measure_Ioi_le
      (hν.max_sub_zero (measure_ne_top _ _)) fun u hu ↦ ?_
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, ← ofReal_cdf]
    exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (hright u (hct.trans hu.le))) _
  · -- Below `c`, compare the put transforms through the distribution functions.
    have hput := integral_max_sub_zero_le_of_forall_measure_Iic_le (μ := μ)
      ((integrable_const t).sub hν).pos_part fun u hu ↦ by
        rw [← ofReal_cdf, ← ofReal_cdf]
        exact ENNReal.ofReal_le_ofReal (hleft u (hu.trans htc))
    rw [integral_max_sub_zero_eq_integral_id_sub_add hμ,
      integral_max_sub_zero_eq_integral_id_sub_add hν]
    linarith

/-- **The cut criterion for the convex order.** Probability measures on `ℝ` with finite first
moment and equal means are in the convex order when `cdf μ ≤ cdf ν` below some `c` and
`cdf ν ≤ cdf μ` from `c` on. -/
theorem convexOrderLE_of_cdf_crossing (hμ : Integrable id μ) (hν : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) (c : ℝ) (hleft : ∀ x < c, cdf μ x ≤ cdf ν x)
    (hright : ∀ x, c ≤ x → cdf ν x ≤ cdf μ x) : ConvexOrderLE μ ν :=
  convexOrderLE_iff_stopLoss.2 ⟨hμ, hν, hmean,
    IncreasingConvexOrderLE.integral_max_sub_zero_le
      (increasingConvexOrderLE_of_cdf_crossing hμ hν hmean.le c hleft hright)⟩

end TauCeti
