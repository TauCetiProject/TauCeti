/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Tents in metric spaces

The tent of height `t` about a point `y` of a pseudo-metric space is the function
`x ↦ max (t - dist x y) 0`. It is `1`-Lipschitz, takes values in `[0, t]` for `t ≥ 0`, and vanishes
off the closed ball of radius `t` about `y`, so it is a standard test function for lower bounds on
the mass a measure puts near a point.

## Main results

* `TauCeti.lipschitzWith_max_sub_dist`: the tent is `1`-Lipschitz.
* `TauCeti.max_sub_dist_eq_zero_of_notMem_closedBall`: the tent vanishes off the closed ball.
* `TauCeti.support_max_sub_dist`: the support of the tent is the open ball of radius `t`.
* `TauCeti.hasCompactSupport_max_sub_dist`: in a proper space, the tent has compact support.
* `TauCeti.sub_le_max_sub_dist`: within distance `s` of `y`, the tent is at least `t - s`.
* `TauCeti.integrable_max_sub_dist`: in a proper space, the tent is integrable for a measure that
  is finite on compacts.
* `TauCeti.mul_measureReal_closedBall_le_integral_max_sub_dist`: the tent of height `t` integrates
  to at least `t / 2` times the measure of the closed ball of radius `t / 2`.
* `TauCeti.integral_max_sub_dist_mul_max_sub_dist_le`: on a product, the product of tents of
  heights `r ≤ t` integrates to at most `r t` times the measure of the closed ball of radius `t`.
-/

public section

open Metric MeasureTheory Set

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- The tent `max (t - dist x y) 0` of height `t` about `y` is `1`-Lipschitz. -/
theorem lipschitzWith_max_sub_dist (y : X) (t : ℝ) :
    LipschitzWith 1 fun x ↦ max (t - dist x y) 0 := by
  simpa using ((LipschitzWith.const t).sub (LipschitzWith.dist_left y)).max_const 0

/-- The tent `max (t - dist x y) 0` of height `t` about `y` vanishes off the closed ball of radius
`t` about `y`. -/
theorem max_sub_dist_eq_zero_of_notMem_closedBall {x y : X} {t : ℝ}
    (h : x ∉ closedBall y t) : max (t - dist x y) 0 = 0 :=
  max_eq_right (by linarith [not_le.1 fun h' ↦ h (mem_closedBall.2 h')])

/-- The support of the tent `max (t - dist x y) 0` of height `t` about `y` is the open ball of
radius `t` about `y`. -/
theorem support_max_sub_dist (y : X) (t : ℝ) :
    Function.support (fun x ↦ max (t - dist x y) 0) = ball y t := by
  ext x
  simp [mem_ball]

/-- Within distance `s` of `y`, the tent `max (t - dist x y) 0` of height `t` is at least
`t - s`. -/
theorem sub_le_max_sub_dist {x y : X} {s : ℝ} (h : dist x y ≤ s) (t : ℝ) :
    t - s ≤ max (t - dist x y) 0 :=
  le_max_of_le_left (by linarith)

/-- In a proper space, the tent `max (t - dist x y) 0` has compact support, inside the closed ball
of radius `t` about `y`. -/
theorem hasCompactSupport_max_sub_dist [ProperSpace X] (y : X) (t : ℝ) :
    HasCompactSupport fun x ↦ max (t - dist x y) 0 :=
  HasCompactSupport.intro (isCompact_closedBall y t) fun _ ↦
    max_sub_dist_eq_zero_of_notMem_closedBall

/-- The tent `max (t - dist x y) 0` of nonnegative height `t` is at most `t`. -/
theorem max_sub_dist_le {t : ℝ} (ht : 0 ≤ t) (x y : X) : max (t - dist x y) 0 ≤ t :=
  max_le (by linarith [dist_nonneg (x := x) (y := y)]) ht

/-- The tent `max (t - dist x y) 0` of height `t ≤ 1` is bounded by `1` in absolute value. -/
theorem abs_max_sub_dist_le_one {t : ℝ} (ht : t ≤ 1) (x y : X) : |max (t - dist x y) 0| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [dist_nonneg (x := x) (y := y)]) zero_le_one

variable [MeasurableSpace X] [ProperSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasureOnCompacts μ]

/-- In a proper space, the tent `max (t - dist x y) 0` is integrable for a measure that is finite
on compacts. -/
theorem integrable_max_sub_dist (y : X) (t : ℝ) :
    Integrable (fun x ↦ max (t - dist x y) 0) μ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (hasCompactSupport_max_sub_dist y t)

/-- The tent `max (t - dist x y) 0` of height `t` integrates to at least `t / 2` times the measure
of the closed ball of radius `t / 2` about `y`. -/
theorem mul_measureReal_closedBall_le_integral_max_sub_dist (y : X) (t : ℝ) :
    t / 2 * μ.real (closedBall y (t / 2)) ≤ ∫ x, max (t - dist x y) 0 ∂μ :=
  (setIntegral_ge_of_const_le_real measurableSet_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne
    (fun _ hx ↦ by simpa only [sub_half] using sub_le_max_sub_dist (mem_closedBall.1 hx) t)
    (integrable_max_sub_dist y t).integrableOn).trans
    (setIntegral_le_integral (integrable_max_sub_dist y t) (ae_of_all _ fun _ ↦ le_max_right _ _))

omit [ProperSpace X] [OpensMeasurableSpace X] in
/-- On a product of pseudo-metric spaces, for `0 ≤ r ≤ t`, the product of the tents of heights
`r` and `t` about `x₀` and `y₀` integrates, against any measure `ν` giving finite mass to the
closed ball of radius `t` about `(x₀, y₀)`, to at most `r t` times the measure of that ball. -/
theorem integral_max_sub_dist_mul_max_sub_dist_le {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace (X × Y)] (ν : Measure (X × Y)) (x₀ : X) (y₀ : Y)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (hK : ν (closedBall (x₀, y₀) t) ≠ ⊤) :
    ∫ p, max (r - dist p.1 x₀) 0 * max (t - dist p.2 y₀) 0 ∂ν ≤
      r * t * ν.real (closedBall (x₀, y₀) t) := by
  calc ∫ p, max (r - dist p.1 x₀) 0 * max (t - dist p.2 y₀) 0 ∂ν
      ≤ ∫ p, (closedBall (x₀, y₀) t).indicator (fun _ ↦ r * t) p ∂ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p ↦ by positivity)
          ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hK))
          (ae_of_all _ fun p ↦ ?_)
        by_cases hp : p ∈ closedBall (x₀, y₀) t
        · rw [indicator_of_mem hp]
          exact mul_le_mul (max_sub_dist_le hr _ _) (max_sub_dist_le (hr.trans hrt) _ _)
            (le_max_right _ _) hr
        · -- Off the ball one of the two coordinates is farther than `t ≥ r`, where its tent
          -- vanishes.
          rw [indicator_of_notMem hp]
          rw [mem_closedBall, Prod.dist_eq, max_le_iff, not_and_or] at hp
          rcases hp with hp | hp
          · simp [max_sub_dist_eq_zero_of_notMem_closedBall (x := p.1) (y := x₀)
              fun h ↦ hp ((mem_closedBall.1 h).trans hrt)]
          · simp [max_sub_dist_eq_zero_of_notMem_closedBall (x := p.2) (y := y₀) (t := t) hp]
    _ = r * t * ν.real (closedBall (x₀, y₀) t) := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]

end TauCeti
