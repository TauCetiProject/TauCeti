/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.Probability.Quantile.StopLoss
import TauCeti.Probability.StochasticOrder.Integral

/-!
# The increasing convex order

For laws `μ, ν` on `ℝ` with finite first moment, `μ` is below `ν` in the increasing convex order,
`TauCeti.IncreasingConvexOrderLE μ ν`, when `∫ φ dμ ≤ ∫ φ dν` for every nondecreasing convex
`φ : ℝ → ℝ` integrable under both. It compares laws by size and variability at once, and it is
implied by the usual stochastic order.

The main result is the stop-loss characterisation `TauCeti.increasingConvexOrderLE_iff_stopLoss`:
for probability measures, the order holds exactly when both laws have finite first moment and the
stop-loss transforms are ordered, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. The test
functions `x ↦ (x - t)⁺` are nondecreasing and convex, which gives one direction. The other comes
from `TauCeti.integral_id_le_of_integral_max_sub_zero_le`, which orders the means, and
`ConvexOn.integral_le_integral_of_integral_max_sub_zero_le`, which approximates a convex function
by maxima of its tangent lines (both in `TauCeti.MeasureTheory.Integral.StopLoss`).

The order can equally be read off the quantile functions:
`TauCeti.increasingConvexOrderLE_iff_quantile` characterises it by the upper quantile integrals,
`∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u` for every level `p ∈ [0, 1]`. The
upper quantile integral at `p` is the least value of `t ↦ (1 - p) t + ∫ (x - t)⁺ dμ`, attained at
`t = μ.quantile p`, and the stop-loss transform at `t` is the greatest value of
`p ↦ ∫ u in Ioo p 1, μ.quantile u - (1 - p) t`, attained at `p = cdf μ t` (both in
`TauCeti.Probability.Quantile.StopLoss`), so the two families of inequalities imply each other.

## Main results

* `TauCeti.IncreasingConvexOrderLE`: the increasing convex order.
* `TauCeti.increasingConvexOrderLE_iff_stopLoss`: the stop-loss characterisation.
* `TauCeti.increasingConvexOrderLE_iff_quantile`: the upper quantile integral characterisation.
* `TauCeti.increasingConvexOrderLE_of_cdf_le`: the usual stochastic order implies the increasing
  convex order for laws with finite first moment.
* Reflexivity and transitivity of the increasing convex order.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (4.A.1), p. 181, and
  Theorems 4.A.2 and 4.A.3, p. 183.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TauCeti

/-- The increasing convex order `μ ≤icx ν` between laws with finite first moment: every
nondecreasing convex `φ` integrable under both laws has `∫ φ dμ ≤ ∫ φ dν`. -/
def IncreasingConvexOrderLE (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧
    ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
      ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν

variable {μ ν ρ : Measure ℝ}

/-- Unfolds the increasing convex order. -/
theorem increasingConvexOrderLE_def : IncreasingConvexOrderLE μ ν ↔
    Integrable id μ ∧ Integrable id ν ∧
      ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  Iff.rfl

/-- The left law in the increasing convex order has finite first moment. -/
theorem IncreasingConvexOrderLE.integrable_left (h : IncreasingConvexOrderLE μ ν) :
    Integrable id μ :=
  h.1

/-- The right law in the increasing convex order has finite first moment. -/
theorem IncreasingConvexOrderLE.integrable_right (h : IncreasingConvexOrderLE μ ν) :
    Integrable id ν :=
  h.2.1

/-- The comparison of expectations of a nondecreasing convex function defining the increasing
convex order. -/
theorem IncreasingConvexOrderLE.integral_le (h : IncreasingConvexOrderLE μ ν) {φ : ℝ → ℝ}
    (hmono : Monotone φ) (hconv : ConvexOn ℝ univ φ) (hφμ : Integrable φ μ)
    (hφν : Integrable φ ν) : ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  h.2.2 φ hmono hconv hφμ hφν

/-- The increasing convex order orders the means. -/
theorem IncreasingConvexOrderLE.integral_id_le (h : IncreasingConvexOrderLE μ ν) :
    ∫ x, x ∂μ ≤ ∫ x, x ∂ν :=
  h.integral_le monotone_id (convexOn_id convex_univ) h.integrable_left h.integrable_right

/-- The increasing convex order orders the stop-loss transforms `∫ (x - t)⁺`, when the larger
law is a finite measure. -/
theorem IncreasingConvexOrderLE.integral_max_sub_zero_le [IsFiniteMeasure ν]
    (h : IncreasingConvexOrderLE μ ν) (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  by_cases hμt : Integrable (fun x ↦ max (x - t) 0) μ
  · exact h.integral_le (monotone_max_sub_zero t) (convexOn_max_sub_zero t) hμt
      (h.integrable_right.max_sub_zero (measure_ne_top _ _))
  · rw [integral_undef hμt]
    exact integral_nonneg fun _ ↦ le_max_right _ _

/-- The increasing convex order is reflexive on laws with finite first moment. -/
theorem increasingConvexOrderLE_refl (hμ : Integrable id μ) : IncreasingConvexOrderLE μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ _ ↦ le_rfl⟩

/-- **Stop-loss characterisation of the increasing convex order.** Probability measures on `ℝ` are
in the increasing convex order exactly when both have finite first moment and their stop-loss
transforms are ordered, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. -/
theorem increasingConvexOrderLE_iff_stopLoss [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IncreasingConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧
      ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, h.integral_max_sub_zero_le⟩, ?_⟩
  rintro ⟨hμ, hν, hstop⟩
  have hmean := integral_id_le_of_integral_max_sub_zero_le hμ hν hstop
  exact ⟨hμ, hν, fun φ hmono hconv hφμ hφν ↦
    hconv.integral_le_integral_of_integral_max_sub_zero_le hμ hν hstop
      (fun _ ↦ mul_le_mul_of_nonneg_left hmean (hmono.monotoneOn _).derivWithin_nonneg) hφμ hφν⟩

/-- The increasing convex order is transitive on probability measures. -/
theorem IncreasingConvexOrderLE.trans [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    [IsProbabilityMeasure ρ] (h₁ : IncreasingConvexOrderLE μ ν)
    (h₂ : IncreasingConvexOrderLE ν ρ) : IncreasingConvexOrderLE μ ρ :=
  increasingConvexOrderLE_iff_stopLoss.2 ⟨h₁.integrable_left, h₂.integrable_right, fun t ↦
    (h₁.integral_max_sub_zero_le t).trans (h₂.integral_max_sub_zero_le t)⟩

/-- The usual stochastic order implies the increasing convex order between probability measures
with finite first moment. -/
theorem increasingConvexOrderLE_of_cdf_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, cdf ν x ≤ cdf μ x) (hμ : Integrable id μ) (hν : Integrable id ν) :
    IncreasingConvexOrderLE μ ν :=
  ⟨hμ, hν, fun φ hmono _ hφμ hφν ↦
    Measure.cdf_le_iff_integral_le_of_monotone.1 h φ hmono hφμ hφν⟩

/-- The increasing convex order between probability measures orders the upper quantile integrals:
`∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u` at every level `p`. -/
theorem IncreasingConvexOrderLE.setIntegral_quantile_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : IncreasingConvexOrderLE μ ν) (p : ℝ) :
    ∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u := by
  rcases le_or_gt p 0 with hp0 | hp0
  · -- The quantile functions vanish at the levels `u ≤ 0`, so both sides are the means.
    have h0 (ρ : Measure ℝ) : ∫ u in Ioo p 1, ρ.quantile u = ∫ u in Ioo 0 1, ρ.quantile u :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_left hp0) fun u hu ↦
          ρ.quantile_of_nonpos (not_lt.1 fun h ↦ hu.2 ⟨h, hu.1.2⟩)
    simpa only [h0, Measure.setIntegral_quantile_eq_integral] using h.integral_id_le
  rcases le_or_gt 1 p with hp1 | hp1
  · simp [hp1]
  -- At an interior level, compare both sides at the threshold `ν.quantile p`, where the bound for
  -- `ν` is attained.
  calc ∫ u in Ioo p 1, μ.quantile u
      ≤ (1 - p) * ν.quantile p + ∫ x, max (x - ν.quantile p) 0 ∂μ :=
        Measure.setIntegral_quantile_le_mul_add_integral_max_sub_zero h.integrable_left hp0.le
          hp1.le _
    _ ≤ (1 - p) * ν.quantile p + ∫ x, max (x - ν.quantile p) 0 ∂ν :=
        (add_le_add_iff_left _).2 (h.integral_max_sub_zero_le _)
    _ = ∫ u in Ioo p 1, ν.quantile u :=
        (Measure.setIntegral_quantile_eq_mul_quantile_add_integral_max_sub_zero
          h.integrable_right ⟨hp0, hp1⟩).symm

/-- **Upper quantile integral characterisation of the increasing convex order.** Probability
measures on `ℝ` are in the increasing convex order exactly when both have finite first moment and
their upper quantile integrals are ordered, `∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1,
ν.quantile u` for every level `p ∈ [0, 1]`. -/
theorem increasingConvexOrderLE_iff_quantile [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IncreasingConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∫ u in Ioo p 1, μ.quantile u ≤ ∫ u in Ioo p 1, ν.quantile u := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, fun p _ ↦ h.setIntegral_quantile_le p⟩,
    ?_⟩
  rintro ⟨hμ, hν, hq⟩
  refine increasingConvexOrderLE_iff_stopLoss.2 ⟨hμ, hν, fun t ↦ ?_⟩
  -- Compare both stop-loss transforms through the upper quantile integrals at `cdf μ t`, where the
  -- bound for `μ` is attained.
  have hp : cdf μ t ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ t, cdf_le_one μ t⟩
  rw [Measure.integral_max_sub_zero_eq_setIntegral_quantile_sub hμ t, sub_le_iff_le_add,
    add_comm]
  exact (hq _ hp).trans
    (Measure.setIntegral_quantile_le_mul_add_integral_max_sub_zero hν hp.1 hp.2 t)

end TauCeti
