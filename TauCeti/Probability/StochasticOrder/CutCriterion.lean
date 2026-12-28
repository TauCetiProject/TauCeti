/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Convex
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.StopLoss

/-!
# The Karlin–Novikoff cut criterion

Let `μ, ν` be probability measures on `ℝ` with `ν` of finite first moment and `∫ x dμ ≤ ∫ x dν`.
If `cdf μ ≤ cdf ν` below a point `c` and `cdf ν ≤ cdf μ` from `c` on, then `μ` is below `ν` in
the increasing convex order; with equal means, `μ` is below `ν` in the convex order.

At `c`, comparison of both tails gives integrability of `(x - c)⁺` and `(c - x)⁺` under `μ`,
hence a finite first moment. Above `c`, compare stop-loss transforms directly through upper
tails. Below `c`, use put–call parity and compare the put transforms through lower tails.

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

/-- **The Karlin–Novikoff cut criterion.** Let `μ, ν` be probability measures on `ℝ` with
`ν` of finite first moment and `∫ x dμ ≤ ∫ x dν`. If `cdf μ ≤ cdf ν` below `c` and
`cdf ν ≤ cdf μ` from `c` on,
then `μ` is below `ν` in the increasing convex order. -/
theorem increasingConvexOrderLE_of_cdf_crossing (hν : Integrable id ν)
    (hmean : ∫ x, x ∂μ ≤ ∫ x, x ∂ν) (c : ℝ) (hleft : ∀ x < c, cdf μ x ≤ cdf ν x)
    (hright : ∀ x, c ≤ x → cdf ν x ≤ cdf μ x) : IncreasingConvexOrderLE μ ν := by
  have call (t : ℝ) (ht : c ≤ t) :=
    (hν.max_sub_zero (t := t) (measure_ne_top _ _))
      |>.integrable_and_integral_le_of_forall_measure_Ioi_le
      (μ := μ) fun u hu ↦ by
        rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
          prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, ← ofReal_cdf]
        exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (hright u (ht.trans hu.le))) _
  have put (t : ℝ) (ht : t ≤ c) :=
    ((integrable_const t).sub hν).pos_part.integrable_and_integral_le_of_forall_measure_Iic_le
      (μ := μ) fun u hu ↦ by
        rw [← ofReal_cdf, ← ofReal_cdf]
        exact ENNReal.ofReal_le_ofReal (hleft u (hu.trans_le ht))
  have hμ : Integrable id μ := by
    refine (((integrable_const c).add (call c le_rfl).1).sub (put c le_rfl).1).congr ?_
    filter_upwards with x
    change c + max (x - c) 0 - max (c - x) 0 = x
    rw [add_sub_assoc, ← neg_sub x c]
    have heq : max (x - c) 0 - max (-(x - c)) 0 = x - c := posPart_sub_negPart _
    rw [heq, add_sub_cancel]
  refine increasingConvexOrderLE_iff_stopLoss.2 ⟨hμ, hν, fun t ↦ ?_⟩
  rcases le_total c t with ht | ht
  · exact (call t ht).2
  rw [hμ.integral_max_sub_zero_eq_integral_id_sub_add,
    hν.integral_max_sub_zero_eq_integral_id_sub_add]
  exact add_le_add (sub_le_sub hmean le_rfl) (put t ht).2

/-- **The cut criterion for the convex order.** Probability measures on `ℝ` with equal means
and `ν` of finite first moment are in the convex order when `cdf μ ≤ cdf ν` below some `c` and
`cdf ν ≤ cdf μ` from `c` on. -/
theorem convexOrderLE_of_cdf_crossing (hν : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) (c : ℝ) (hleft : ∀ x < c, cdf μ x ≤ cdf ν x)
    (hright : ∀ x, c ≤ x → cdf ν x ≤ cdf μ x) : ConvexOrderLE μ ν := by
  have hi := increasingConvexOrderLE_of_cdf_crossing hν hmean.le c hleft hright
  exact convexOrderLE_iff_stopLoss.2 ⟨hi.integrable_left, hν, hmean, hi.integral_max_sub_zero_le⟩

end TauCeti
