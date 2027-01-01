/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Discrete subgroups of seminormed groups

The nontrivial elements of a discrete subgroup of a seminormed group have norms bounded below by a
positive constant. This is the converse of Mathlib's `DiscreteTopology.of_forall_le_norm'` and
`DiscreteTopology.of_forall_le_norm`, applied to the subgroup.

## Main results

* `Subgroup.exists_pos_le_norm_of_ne_one` and `AddSubgroup.exists_pos_le_norm_of_ne_zero`: the
  positive lower bound.
-/

public section

/-- The nontrivial elements of a discrete subgroup of a seminormed group have norms bounded below by
a positive constant. -/
@[to_additive /-- The nonzero elements of a discrete additive subgroup of a seminormed additive
group have norms bounded below by a positive constant. -/]
theorem Subgroup.exists_pos_le_norm_of_ne_one {G : Type*} [SeminormedGroup G] (Λ : Subgroup G)
    [DiscreteTopology Λ] : ∃ r > 0, ∀ l ∈ Λ, l ≠ 1 → r ≤ ‖l‖ := by
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_singleton_iff.1 (isOpen_discrete ({1} : Set Λ))
  refine ⟨r, hr, fun l hl hl1 ↦ not_lt.1 fun hlt ↦ hl1 ?_⟩
  have hdist : dist (⟨l, hl⟩ : Λ) 1 < r := by
    rwa [Subtype.dist_eq, OneMemClass.coe_one, dist_one_right]
  exact congrArg Subtype.val (hr' ⟨l, hl⟩ hdist)
