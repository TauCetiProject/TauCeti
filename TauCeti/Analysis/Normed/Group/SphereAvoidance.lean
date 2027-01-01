/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Spheres avoiding a set

Spheres about zero of different radii are disjoint, so a countable set misses spheres of
arbitrarily small positive radius (`Set.Countable.exists_pos_lt_forall_norm_eq_notMem`). And if a
map continuous on a closed ball of a proper space sends no point of the boundary sphere into a
closed set `Z`, then by compactness it sends no point of a thin shell near this sphere into `Z`
(`ContinuousOn.exists_lt_forall_norm_lt`). Together, a disc meeting a closed set countably often
can be shrunk to one that misses it near its boundary circle.

## Main results

* `Set.Countable.exists_pos_lt_forall_norm_eq_notMem`: a countable set misses spheres about zero
  of arbitrarily small positive radius.
* `ContinuousOn.exists_lt_forall_norm_lt`: a map sending no point of the boundary sphere of a
  closed ball into a closed set sends no point of a shell near the sphere into it.
-/

public section

open Metric Set

/-- A countable set misses spheres about zero of arbitrarily small positive radius. -/
theorem Set.Countable.exists_pos_lt_forall_norm_eq_notMem {E : Type*} [Norm E] {C : Set E}
    (hC : C.Countable) {ε : ℝ} (hε : 0 < ε) : ∃ R > 0, R < ε ∧ ∀ z : E, ‖z‖ = R → z ∉ C := by
  obtain ⟨R, hR, hRC⟩ := ((hC.image norm).dense_compl ℝ).exists_between hε
  exact ⟨R, hRC.1, hRC.2, fun z hz hzC ↦ hR ⟨z, hzC, hz⟩⟩

/-- If a map continuous on the closed ball of radius `R` about zero in a proper space sends no
point of the sphere of radius `R` into a closed set `Z`, then for some `ρ < R` it sends no point `z`
of the closed ball with `ρ ≤ ‖z‖` into `Z`. -/
theorem ContinuousOn.exists_lt_forall_norm_lt {E X : Type*} [SeminormedAddGroup E] [ProperSpace E]
    [TopologicalSpace X] {f : E → X} {R : ℝ} (hf : ContinuousOn f (closedBall 0 R)) {Z : Set X}
    (hZ : IsClosed Z) (h : ∀ z : E, ‖z‖ = R → f z ∉ Z) :
    ∃ ρ < R, ∀ z ∈ closedBall (0 : E) R, f z ∈ Z → ‖z‖ < ρ := by
  rcases le_or_gt R 0 with hR | hR
  · -- The closed ball is at most the sphere `{0}` of radius `R = 0`, which misses `Z`.
    exact ⟨R - 1, sub_one_lt R, fun z hz hzZ ↦ h z (le_antisymm (mem_closedBall_zero_iff.1 hz)
      (hR.trans (norm_nonneg z))) hzZ |>.elim⟩
  obtain ⟨ρ, hρ, hsub⟩ := exists_pos_lt_subset_ball hR
    (hf.preimage_isClosed_of_isClosed isClosed_closedBall hZ) fun z hz ↦ mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h' ↦ h z h' hz.2)
  exact ⟨ρ, hρ.2, fun z hz hzZ ↦ mem_ball_zero_iff.1 (hsub ⟨hz, hzZ⟩)⟩
