/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel.Doubling
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Standard kernels for Haar measure

On a finite-dimensional real normed space the volume and power-law formulations of a
standard kernel agree, up to the mass of the unit ball. There is a difference at the
endpoint of the smoothness range: `IsStandardKernel` uses a strict inequality, while
`IsMeasureStandardKernel` includes the sphere. In a real normed space every such sphere
is approached from inside the ball, so continuity gives the same constant on the sphere.
-/

public section

open MeasureTheory Metric Module
open scoped NNReal

namespace TauCeti

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup G]
  {K : V → V → G} {C : ℝ≥0} {δ n : ℝ}

/-- In a real normed space the smoothness estimate holds also at half the distance
between the arguments, with no loss in the constant. -/
theorem IsStandardKernel.norm_sub_add_norm_sub_le_of_le (h : IsStandardKernel K n C δ)
    {x y y' : V} (hxy : x ≠ y) (hy : 2 * dist y y' ≤ dist x y) :
    ‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤ C * dist y y' ^ δ / dist x y ^ (n + δ) := by
  let s := ball y (dist x y / 2)
  have hs : closure s = closedBall y (dist x y / 2) :=
    closure_ball y (half_pos (dist_pos.2 hxy)).ne'
  have hx : x ∉ closure s := by
    rw [hs, mem_closedBall, not_le]
    exact half_lt_self (dist_pos.2 hxy)
  have hy' : y' ∈ closure s := by
    rw [hs, mem_closedBall, dist_comm]
    linarith
  refine le_on_closure (s := s) (f := fun z ↦ ‖K x y - K x z‖ + ‖K y x - K z x‖)
    (g := fun z ↦ C * dist y z ^ δ / dist x y ^ (n + δ)) ?_ ?_ ?_ hy'
  · intro z hz
    exact h.norm_sub_add_norm_sub_le x y z (by linarith [mem_ball'.1 hz])
  · exact (continuousOn_const.sub (h.continuousOn_of_notMem hx)).norm.add
      (continuousOn_const.sub (h.swap.continuousOn_of_notMem hx)).norm
  · exact (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
      (fun _ ↦ Or.inr h.exponent_pos.le))).div_const _ |>.continuousOn

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

/-- **Volume normalization of standard kernels.** For Haar measure on a finite-dimensional
real normed space, dividing the kernel constant by the mass of the unit ball converts the
ball-volume estimates to the usual dimension-dependent ones, in both directions. -/
theorem isMeasureStandardKernel_addHaar_iff :
    IsMeasureStandardKernel K μ C δ ↔
      IsStandardKernel K (finrank ℝ V) (C / (μ (ball 0 1)).toNNReal) δ := by
  have size (x y : V) (hxy : x ≠ y) :
      (C : ℝ) / μ.real (ball x (dist x y)) =
        ((C / (μ (ball 0 1)).toNNReal : ℝ≥0) : ℝ) / dist x y ^ (finrank ℝ V : ℝ) := by
    rw [μ.addHaar_real_ball_of_pos x (dist_pos.2 hxy), NNReal.coe_div,
      ENNReal.coe_toNNReal_eq_toReal, Real.rpow_natCast, measureReal_def]
    ring
  have smooth (x y z : V) (hxy : x ≠ y) :
      C * (dist y z / dist x y) ^ δ / μ.real (ball x (dist x y)) =
        ((C / (μ (ball 0 1)).toNNReal : ℝ≥0) : ℝ) * dist y z ^ δ /
          dist x y ^ ((finrank ℝ V : ℝ) + δ) := by
    rw [mul_div_right_comm, size x y hxy, Real.div_rpow dist_nonneg dist_nonneg,
      Real.rpow_add (dist_pos.2 hxy)]
    ring
  constructor
  · intro h
    refine ⟨h.exponent_pos, fun x y hxy ↦ ?_, fun x y z hz ↦ ?_⟩
    · rw [← size x y hxy]
      exact h.norm_le x y hxy
    · have hxy := dist_pos.1 ((mul_nonneg zero_le_two dist_nonneg).trans_lt hz)
      rw [← smooth x y z hxy]
      exact h.norm_sub_add_norm_sub_le x y z hxy hz.le
  · intro h
    refine ⟨h.exponent_pos, fun x y hxy ↦ ?_, fun x y z hxy hz ↦ ?_⟩
    · rw [size x y hxy]
      exact h.norm_le x y hxy
    · rw [smooth x y z hxy]
      exact h.norm_sub_add_norm_sub_le_of_le hxy hz

end TauCeti
