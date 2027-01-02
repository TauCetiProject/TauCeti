/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.NonemptyCompacts
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Closed balls as grains

The grains of a Boolean model are random nonempty compact sets. This file describes the grains which
are closed balls about the origin. The radius of a grain `K` is read off as its Hausdorff distance
to `{0}`, the smallest `r` such that `K ⊆ closedBall 0 r`. In a nontrivial real normed space it
recovers the radius from the ball. The radius is a Lipschitz function of the grain, and the ball a
Lipschitz function of the radius, so both maps are measurable for the Borel σ-algebra of the
Hausdorff metric.

## Main definitions

* `TopologicalSpace.NonemptyCompacts.grainRadius K`: the Hausdorff distance from the grain `K` to
  `{0}`.
* `TauCeti.ballGrain E r`: the closed ball `closedBall 0 (max r 0)` of `E` as a grain.

## Main results

* `TopologicalSpace.NonemptyCompacts.grainRadius_le_iff`: the radius of `K` is at most `r` exactly
  when `K ⊆ closedBall 0 r`.
* `TauCeti.grainRadius_ballGrain`: the radius read off `ballGrain E r` is `max r 0` when `E` is a
  nontrivial proper real normed space.
* `TopologicalSpace.NonemptyCompacts.lipschitzWith_grainRadius`,
  `TopologicalSpace.NonemptyCompacts.measurable_grainRadius`, `TauCeti.lipschitzWith_ballGrain`,
  `TauCeti.measurable_ballGrain`: the two maps are `1`-Lipschitz and measurable.
-/

public section

open Metric Set TopologicalSpace

attribute [local instance] TauCeti.compactsMeasurableSpace

/-! ### The radius of a grain -/

namespace TopologicalSpace.NonemptyCompacts

variable {E : Type*} [MetricSpace E] [Zero E]

/-- The radius read off a grain: its Hausdorff distance to `{0}`. -/
noncomputable def grainRadius (K : NonemptyCompacts E) : ℝ :=
  hausdorffDist (K : Set E) {0}

theorem grainRadius_def (K : NonemptyCompacts E) :
    K.grainRadius = hausdorffDist (K : Set E) {0} := (rfl)

/-- The radius of a grain is its distance to the grain `{0}`. -/
theorem grainRadius_eq_dist (K : NonemptyCompacts E) : K.grainRadius = dist K {0} := by
  rw [grainRadius_def, NonemptyCompacts.dist_eq, NonemptyCompacts.coe_singleton]

theorem grainRadius_nonneg (K : NonemptyCompacts E) : 0 ≤ K.grainRadius := hausdorffDist_nonneg

/-- The radius of a grain is at most `r` exactly when the grain lies in the closed ball of radius
`r` about the origin. -/
theorem grainRadius_le_iff {K : NonemptyCompacts E} {r : ℝ} :
    K.grainRadius ≤ r ↔ (K : Set E) ⊆ closedBall 0 r := by
  rw [grainRadius_def]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have := infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_of_nonempty_of_bounded
      K.nonempty (singleton_nonempty 0) K.isCompact.isBounded Bornology.isBounded_singleton)
    rw [infDist_singleton] at this
    exact mem_closedBall.2 (this.trans h)
  · obtain ⟨x, hx⟩ := K.nonempty
    exact hausdorffDist_le_of_mem_dist (dist_nonneg.trans (mem_closedBall.1 (h hx)))
      (fun y hy ↦ ⟨0, rfl, h hy⟩) fun y hy ↦ ⟨x, hx, by
        rw [mem_singleton_iff.1 hy, dist_comm]
        exact h hx⟩

/-- The radius of the grain `{x}` is the distance from `x` to the origin. -/
@[simp]
theorem grainRadius_singleton (x : E) : ({x} : NonemptyCompacts E).grainRadius = dist x 0 := by
  rw [grainRadius_eq_dist]
  exact isometry_singleton.dist_eq x 0

/-- The radius of a grain is a `1`-Lipschitz function of the grain. -/
theorem lipschitzWith_grainRadius : LipschitzWith 1 (grainRadius : NonemptyCompacts E → ℝ) := by
  rw [funext grainRadius_eq_dist]
  exact LipschitzWith.dist_left _

@[fun_prop]
theorem measurable_grainRadius : Measurable (grainRadius : NonemptyCompacts E → ℝ) :=
  have := TauCeti.borelSpace_nonemptyCompacts E
  lipschitzWith_grainRadius.continuous.measurable

end TopologicalSpace.NonemptyCompacts

namespace TauCeti

open TopologicalSpace.NonemptyCompacts

/-! ### Balls as grains -/

section Metric

/-- The closed ball `closedBall 0 (max r 0)` as a grain. -/
def ballGrain (E : Type*) [MetricSpace E] [Zero E] [ProperSpace E] (r : ℝ) : NonemptyCompacts E :=
  ⟨⟨closedBall 0 (max r 0), isCompact_closedBall 0 _⟩, nonempty_closedBall.2 (le_max_right r 0)⟩

variable {E : Type*} [MetricSpace E] [Zero E] [ProperSpace E]

@[simp]
theorem coe_ballGrain (r : ℝ) : (ballGrain E r : Set E) = closedBall 0 (max r 0) := (rfl)

/-- For `r ≤ 0` the grain `ballGrain E r` is `{0}`. -/
theorem ballGrain_of_nonpos {r : ℝ} (hr : r ≤ 0) : ballGrain E r = {0} :=
  SetLike.coe_injective <| by
    rw [coe_ballGrain, max_eq_right hr, closedBall_zero, NonemptyCompacts.coe_singleton]

@[simp]
theorem ballGrain_zero : ballGrain E 0 = {0} := ballGrain_of_nonpos le_rfl

end Metric

section Normed

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

@[simp]
theorem mem_ballGrain_iff {x : E} {r : ℝ} : x ∈ ballGrain E r ↔ ‖x‖ ≤ max r 0 := by
  rw [← SetLike.mem_coe, coe_ballGrain, mem_closedBall_zero_iff]

variable [NormedSpace ℝ E]

/-- The radius read off the closed ball `ballGrain E r` is `max r 0`. The space must be nontrivial:
on a point the radius is always `0`. -/
@[simp]
theorem grainRadius_ballGrain [Nontrivial E] (r : ℝ) : (ballGrain E r).grainRadius = max r 0 := by
  refine le_antisymm (grainRadius_le_iff.2 (coe_ballGrain r).subset) ?_
  obtain ⟨x, hx⟩ := _root_.exists_norm_eq E (le_max_right r 0)
  rw [← hx, ← mem_closedBall_zero_iff]
  exact grainRadius_le_iff.1 le_rfl (mem_ballGrain_iff.2 hx.le)

/-- The grain `ballGrain E r` is a `1`-Lipschitz function of `r`. -/
theorem lipschitzWith_ballGrain : LipschitzWith 1 (ballGrain E) := by
  refine LipschitzWith.of_dist_le_mul fun r s ↦ ?_
  rw [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq, coe_ballGrain,
    coe_ballGrain]
  -- A point of the ball of radius `a` is within `|a - b|` of the ball of radius `b`.
  have key (a b : ℝ) (hb : 0 ≤ b) (x : E) (hx : x ∈ closedBall 0 a) :
      ∃ y ∈ closedBall (0 : E) b, dist x y ≤ |a - b| := by
    obtain ⟨y, hxy, hy⟩ := exists_dist_le_le (x := x) (z := 0) (abs_nonneg (a - b)) hb
      ((mem_closedBall.1 hx).trans (by linarith [le_abs_self (a - b)]))
    exact ⟨y, mem_closedBall.2 hy, hxy⟩
  have hle : |max r 0 - max s 0| ≤ dist r s := by
    rw [Real.dist_eq]
    exact abs_max_sub_max_le_abs r s 0
  refine hausdorffDist_le_of_mem_dist dist_nonneg (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨y, hy, hxy⟩ := key _ _ (le_max_right s 0) x hx
    exact ⟨y, hy, hxy.trans hle⟩
  · obtain ⟨y, hy, hxy⟩ := key _ _ (le_max_right r 0) x hx
    exact ⟨y, hy, hxy.trans (abs_sub_comm (max r 0) _ ▸ hle)⟩

@[fun_prop]
theorem measurable_ballGrain : Measurable (ballGrain E) :=
  have := borelSpace_nonemptyCompacts E
  lipschitzWith_ballGrain.continuous.measurable

end Normed

end TauCeti
