/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Discrete dynamical distance

The distance `TauCeti.dynamicalDistance` takes the maximum of the distances along the first `n`
iterates of a map. Its open balls of positive radius are the Bowen balls defined using Mathlib's
`Dynamics.dynEntourage`.
-/

public section

open Function

namespace TauCeti

variable {X : Type*}

section NNDist

variable [NNDist X]

/-- The maximum of the distances between the first `n` iterates of `x` and `y` under `T`.
At `n = 0` the distance is zero. -/
noncomputable def dynamicalDistance (T : X → X) (n : ℕ) (x y : X) : ℝ :=
  ((Finset.range n).sup fun k ↦ nnDist (T^[k] x) (T^[k] y) : NNReal)

/-- The dynamical distance is the supremum of the distances at times `k < n`. -/
@[simp] theorem dynamicalDistance_def (T : X → X) (n : ℕ) (x y : X) :
    dynamicalDistance T n x y =
      ((Finset.range n).sup fun k ↦ nnDist (T^[k] x) (T^[k] y) : NNReal) := by
  rw [dynamicalDistance]

/-- The dynamical distance over zero iterates is `0`. -/
theorem dynamicalDistance_zero (T : X → X) (x y : X) : dynamicalDistance T 0 x y = 0 := by
  simp only [dynamicalDistance_def, Finset.range_zero, Finset.sup_empty, NNReal.bot_eq_zero,
    NNReal.coe_zero]
end NNDist

variable [PseudoMetricSpace X]

/-- The dynamical distance over one iterate is the original `dist`. -/
theorem dynamicalDistance_one (T : X → X) (x y : X) : dynamicalDistance T 1 x y = dist x y := by
  rw [dynamicalDistance_def, Finset.range_one, Finset.sup_singleton, coe_nnDist]
  simp only [iterate_zero_apply]

/-- Membership in the Bowen ball of positive radius `ε`, defined by the distance inequalities
at each time `k < n`, is equivalent to `dynamicalDistance T n x y < ε`.
This is not a `@[simp]` lemma because `SetRel.mem_ball` already simplifies the left-hand side. -/
theorem mem_ball_dynEntourage_iff_dynamicalDistance_lt {T : X → X} {n : ℕ}
    {x y : X} {ε : ℝ} (hε : 0 < ε) :
    y ∈ (Dynamics.dynEntourage T {p | dist p.1 p.2 < ε} n).ball x ↔
      dynamicalDistance T n x y < ε := by
  lift ε to NNReal using hε.le
  have hε' : (⊥ : NNReal) < ε := NNReal.coe_pos.mp hε
  rw [dynamicalDistance_def, NNReal.coe_lt_coe, Finset.sup_lt_iff hε']
  simp only [Dynamics.mem_ball_dynEntourage, Metric.ball_eq_ball', Metric.mem_ball',
    Finset.mem_range]
  simp only [← coe_nnDist, NNReal.coe_lt_coe]

end TauCeti
