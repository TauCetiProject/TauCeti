/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Topology.Order.ProjIcc

/-!
# Bounded continuous truncations of the positive part

Truncated means converge to the mean of the positive part for integrable laws.
For nonnegative laws a uniform bound on these means suffices for integrability.
-/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace TauCeti

/-- The truncation `x ↦ max 0 (min x k)` as a bounded continuous function. -/
noncomputable def positiveTruncation (k : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ max 0 (min x k)) (by fun_prop) k
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le k.cast_nonneg (min_le_right _ _)

/-- Evaluation of the bounded truncation. -/
@[simp]
theorem positiveTruncation_apply (k : ℕ) (x : ℝ) : positiveTruncation k x = max 0 (min x k) := (rfl)

/-- On nonnegative inputs only the upper cutoff acts. -/
theorem positiveTruncation_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    positiveTruncation k x = min x k := by
  rw [positiveTruncation_apply, max_eq_right (le_min hx k.cast_nonneg)]

/-- The truncations converge pointwise to the positive part. -/
theorem tendsto_positiveTruncation (x : ℝ) :
    Tendsto (fun k ↦ positiveTruncation k x) atTop (𝓝 (max 0 x)) := by
  simpa only [positiveTruncation_apply, Function.comp_def, min_comm] using
    (tendsto_comp_min_atTop (g := fun y ↦ max 0 y) x).comp tendsto_natCast_atTop_atTop

/-- For a law with a mean, the truncated means converge to the mean of the positive part. -/
theorem _root_.MeasureTheory.Integrable.tendsto_integral_positiveTruncation
    {ν : Measure ℝ} (hν : Integrable (fun x ↦ x) ν) :
    Tendsto (fun k ↦ ∫ x, positiveTruncation k x ∂ν) atTop (𝓝 (∫ x, max 0 x ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |x|)
    (fun k ↦ (positiveTruncation k).continuous.aestronglyMeasurable) hν.abs
    (fun k ↦ ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ tendsto_positiveTruncation)
  rw [positiveTruncation_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg x) ((min_le_left _ _).trans (le_abs_self x))

/-- A law on `[0, ∞)` with bounded truncated means has a mean. -/
theorem integrable_of_integral_positiveTruncation_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {C : ℝ} (h : ∀ k, ∫ x, positiveTruncation k x ∂ν ≤ C) :
    Integrable (fun x ↦ x) ν := by
  refine integrable_of_tendsto_of_integral_le (F := fun k ↦ positiveTruncation k) (l := atTop)
    (.of_forall fun k ↦ (positiveTruncation k).integrable ν) (.of_forall fun k ↦ ?_)
    ?_ (.of_forall h)
  · exact ae_of_all _ fun x ↦ by
      rw [positiveTruncation_apply]
      exact le_max_left _ _
  filter_upwards [hν] with x hx
  simpa only [max_eq_right hx] using tendsto_positiveTruncation x

end TauCeti
