/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Discrete dynamical distance

The distance `TauCeti.dynamicalDistance` takes the maximum of the distances along the first `n`
iterates of a map. Its open balls of positive radius and closed balls of nonnegative radius
are the corresponding Bowen balls defined using Mathlib’s `Dynamics.dynEntourage`. The Bowen balls
of a continuous map defined by strict inequalities are open, hence measurable
(`TauCeti.isOpen_dynEntourage_dist_lt_ball`, `TauCeti.measurableSet_dynEntourage_dist_lt_ball`).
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

/-- `dynamicalDistance` is the supremum of the first `n` orbit `nnDist` values, computed in
`NNReal` and coerced to `ℝ`.

Use this formula explicitly to unfold `dynamicalDistance` at a general horizon. -/
theorem dynamicalDistance_def (T : X → X) (n : ℕ) (x y : X) :
    dynamicalDistance T n x y =
      ((Finset.range n).sup fun k ↦ nnDist (T^[k] x) (T^[k] y) : NNReal) := by
  rfl

/-- The dynamical distance over zero iterates is `0`. -/
@[simp] theorem dynamicalDistance_zero (T : X → X) (x y : X) : dynamicalDistance T 0 x y = 0 := by
  rw [dynamicalDistance_def, Finset.range_zero, Finset.sup_empty, bot_eq_zero,
    NNReal.coe_zero]

/-- The dynamical distance is nonnegative, including at a horizon of zero. -/
theorem dynamicalDistance_nonneg (T : X → X) (n : ℕ) (x y : X) : 0 ≤ dynamicalDistance T n x y := by
  rw [dynamicalDistance_def]
  exact NNReal.coe_nonneg _

/-- Extending the horizon can only increase the dynamical distance. -/
theorem dynamicalDistance_monotone (T : X → X) (x y : X) :
    Monotone (fun n ↦ dynamicalDistance T n x y) := by
  intro m n hmn
  simp only [dynamicalDistance_def, NNReal.coe_le_coe]
  exact Finset.sup_mono (Finset.range_subset_range.mpr hmn)

/-- The dynamical distance at time `n` is bounded by the distance at time `n + 1`. -/
theorem dynamicalDistance_le_succ (T : X → X) (n : ℕ) (x y : X) :
    dynamicalDistance T n x y ≤ dynamicalDistance T (n + 1) x y :=
  dynamicalDistance_monotone T x y (Nat.le_succ n)

end NNDist

variable [PseudoMetricSpace X]

/-- Swapping the two starting points preserves their dynamical distance. -/
theorem dynamicalDistance_comm (T : X → X) (n : ℕ) (x y : X) :
    dynamicalDistance T n x y = dynamicalDistance T n y x := by
  rw [dynamicalDistance_def, dynamicalDistance_def]
  exact congrArg NNReal.toReal (Finset.sup_congr rfl fun k _ ↦ nnDist_comm _ _)

/-- The distance at any time `k < n` is bounded by the dynamical distance. -/
theorem dist_iterate_le_dynamicalDistance {T : X → X} {k n : ℕ} (x y : X) (hk : k < n) :
    dist (T^[k] x) (T^[k] y) ≤ dynamicalDistance T n x y := by
  rw [← coe_nnDist, dynamicalDistance_def, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun i ↦ nnDist (T^[i] x) (T^[i] y)) (Finset.mem_range.mpr hk)

/-- The dynamical distance is less than a positive radius iff every iterate before `n`
has distance less than that radius.

This is not a `@[simp]` lemma: it expands a single comparison into a quantified family. -/
theorem dynamicalDistance_lt_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} (hε : 0 < ε) :
    dynamicalDistance T n x y < ε ↔ ∀ k < n, dist (T^[k] x) (T^[k] y) < ε := by
  lift ε to NNReal using hε.le
  have hε' : (⊥ : NNReal) < ε := NNReal.coe_pos.mp hε
  rw [dynamicalDistance_def]
  simp only [← coe_nnDist, NNReal.coe_lt_coe, Finset.sup_lt_iff hε',
    Finset.mem_range]

/-- The dynamical distance is at most a nonnegative radius iff every iterate before `n`
has distance at most that radius.

This is not a `@[simp]` lemma: it expands a single comparison into a quantified family. -/
theorem dynamicalDistance_le_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} (hε : 0 ≤ ε) :
    dynamicalDistance T n x y ≤ ε ↔ ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ ε := by
  lift ε to NNReal using hε
  rw [dynamicalDistance_def]
  simp only [← coe_nnDist, NNReal.coe_le_coe, Finset.sup_le_iff,
    Finset.mem_range]

/-- The dynamical distance from a point to itself is zero. -/
@[simp] theorem dynamicalDistance_self (T : X → X) (n : ℕ) (x : X) :
    dynamicalDistance T n x x = 0 := by
  apply le_antisymm
  · have hzero : (0 : ℝ) ≤ 0 := le_rfl
    exact (dynamicalDistance_le_iff hzero).mpr fun k _ => by simp
  · exact dynamicalDistance_nonneg T n x x

/-- The dynamical distance satisfies the triangle inequality. -/
theorem dynamicalDistance_triangle (T : X → X) (n : ℕ) (x y z : X) :
    dynamicalDistance T n x z ≤ dynamicalDistance T n x y + dynamicalDistance T n y z := by
  apply (dynamicalDistance_le_iff (add_nonneg (dynamicalDistance_nonneg T n x y)
    (dynamicalDistance_nonneg T n y z))).mpr
  intro k hk
  calc
    dist (T^[k] x) (T^[k] z) ≤ dist (T^[k] x) (T^[k] y) + dist (T^[k] y) (T^[k] z) :=
      dist_triangle _ _ _
    _ ≤ dynamicalDistance T n x y + dynamicalDistance T n y z :=
      add_le_add (dist_iterate_le_dynamicalDistance x y hk)
        (dist_iterate_le_dynamicalDistance y z hk)

/-- At a successor horizon, the dynamical distance is the maximum of the initial distance
and the dynamical distance between the images at the preceding horizon. -/
theorem dynamicalDistance_succ (T : X → X) (n : ℕ) (x y : X) :
    dynamicalDistance T (n + 1) x y = max (dist x y) (dynamicalDistance T n (T x) (T y)) := by
  apply le_antisymm
  · apply (dynamicalDistance_le_iff (dist_nonneg.trans (le_max_left _ _))).mpr
    intro k hk
    cases k with
    | zero => simpa only [iterate_zero_apply] using le_max_left (dist x y) _
    | succ k =>
      rw [iterate_succ_apply, iterate_succ_apply]
      exact (dist_iterate_le_dynamicalDistance _ _ (Nat.lt_of_succ_lt_succ hk)).trans
        (le_max_right _ _)
  · refine max_le ?_ ?_
    · simpa only [iterate_zero_apply] using
        (dist_iterate_le_dynamicalDistance (T := T) x y (Nat.zero_lt_succ n))
    · apply (dynamicalDistance_le_iff (dynamicalDistance_nonneg T (n + 1) x y)).mpr
      intro k hk
      simpa only [iterate_succ_apply] using
        (dist_iterate_le_dynamicalDistance (T := T) x y (Nat.succ_lt_succ hk))

/-- The dynamical distance over one iterate is the original `dist`. -/
@[simp] theorem dynamicalDistance_one (T : X → X) (x y : X) :
    dynamicalDistance T 1 x y = dist x y := by
  rw [dynamicalDistance_succ, dynamicalDistance_zero, max_eq_left dist_nonneg]

/-- Membership in the Bowen ball of positive radius `ε`, defined by the distance inequalities
at each time `k < n`, is equivalent to `dynamicalDistance T n x y < ε`.
This is not a `@[simp]` lemma because `SetRel.mem_ball` already simplifies the left-hand side. -/
theorem mem_ball_dynEntourage_iff_dynamicalDistance_lt {T : X → X} {n : ℕ}
    {x y : X} {ε : ℝ} (hε : 0 < ε) :
    y ∈ (Dynamics.dynEntourage T {p | dist p.1 p.2 < ε} n).ball x ↔
      dynamicalDistance T n x y < ε := by
  rw [Dynamics.mem_ball_dynEntourage, dynamicalDistance_comm T n x y]
  simp only [SetRel.mem_ball, Set.mem_ofPred_eq, dynamicalDistance_lt_iff hε]

/-- Membership in the closed Bowen ball of nonnegative radius `ε` is equivalent to
`dynamicalDistance T n x y ≤ ε`.
This is not a `@[simp]` lemma because `SetRel.mem_ball` already simplifies the left-hand side. -/
theorem mem_ball_dynEntourage_iff_dynamicalDistance_le {T : X → X} {n : ℕ}
    {x y : X} {ε : ℝ} (hε : 0 ≤ ε) :
    y ∈ (Dynamics.dynEntourage T {p | dist p.1 p.2 ≤ ε} n).ball x ↔
      dynamicalDistance T n x y ≤ ε := by
  rw [Dynamics.mem_ball_dynEntourage, dynamicalDistance_comm T n x y]
  simp only [SetRel.mem_ball, Set.mem_ofPred_eq, dynamicalDistance_le_iff hε]

/-- The Bowen ball `B_n(x, ε)`, the set of `y` with `dist (T^[k] x) (T^[k] y) < ε` for all
`k < n`, is the ball about `x` of the dynamical entourage of the strict `ε`-neighbourhood of the
diagonal. -/
theorem ball_dynEntourage_eq_setOf_forall_dist_lt (T : X → X) (x : X) (ε : ℝ) (n : ℕ) :
    (Dynamics.dynEntourage T {p : X × X | dist p.1 p.2 < ε} n).ball x =
      {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε} := by
  ext y
  rw [Dynamics.mem_ball_dynEntourage]
  simp [dist_comm]

/-- The Bowen balls of a continuous map, for the strict distance inequality, are open. -/
theorem isOpen_dynEntourage_dist_lt_ball {T : X → X} (hT : Continuous T) (ε : ℝ) (n : ℕ) (x : X) :
    IsOpen ((Dynamics.dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) :=
  UniformSpace.isOpen_ball x
    (isOpen.dynEntourage hT (isOpen_lt continuous_dist continuous_const) n)

/-- The Bowen balls of a continuous map, for the strict distance inequality, are measurable. -/
theorem measurableSet_dynEntourage_dist_lt_ball [MeasurableSpace X] [OpensMeasurableSpace X]
    {T : X → X} (hT : Continuous T) (ε : ℝ) (n : ℕ) (x : X) :
    MeasurableSet ((Dynamics.dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) :=
  (isOpen_dynEntourage_dist_lt_ball hT ε n x).measurableSet

end TauCeti
