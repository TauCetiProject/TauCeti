/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.Normed.Group.Basic

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Uniform
import TauCeti.Topology.Algebra.GroupAction.Macbeath.Basic

/-!
# Short generators from an open ball cover

If open balls of radius `s / 2` centered at a subgroup of a preconnected seminormed group
cover the ambient group, the elements of the subgroup of norm strictly less than `s` generate it.
The same holds for additive groups, without commutativity.

This is the generation part of Macbeath's argument (Bridson–Haefliger, *Metric Spaces of
Non-Positive Curvature*, Theorem I.8.10(1)): a translate of the ball at the identity can meet
that ball only if the translating element is short.
-/

public section

open Set
open scoped Pointwise

namespace Subgroup

/-- If the open balls of radius `s / 2` centered at a subgroup of a preconnected seminormed
group cover the ambient group, its elements of norm strictly less than `s` generate it. -/
theorem closure_inter_ball_eq_of_forall_exists_dist_lt {G : Type*}
    [SeminormedGroup G] [PreconnectedSpace G] (L : Subgroup G) {s : ℝ}
    (hcover : ∀ x : G, ∃ y ∈ L, dist x y < s / 2) :
    closure ((L : Set G) ∩ Metric.ball 1 s) = L := by
  let : ConnectedSpace G := ⟨inferInstance⟩
  let : ContinuousConstSMul L G := ⟨fun y ↦ continuous_const_smul (y : G)⟩
  have hball (y : L) : y • Metric.ball (1 : G) (s / 2) = Metric.ball (y : G) (s / 2) := by
    change (y : G) • Metric.ball (1 : G) (s / 2) = _
    rw [Metric.smul_ball, smul_eq_mul, mul_one]
  have hU : ⋃ y : L, y • Metric.ball (1 : G) (s / 2) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, hy, hxy⟩ := hcover x
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, (hball ⟨y, hy⟩).symm ▸ Metric.mem_ball.mpr hxy⟩
  have hgen : closure (TauCeti.macbeathGenerators L (Metric.ball (1 : G) (s / 2))) = ⊤ :=
    TauCeti.closure_macbeathGenerators_eq_top Metric.isOpen_ball hU
  refine le_antisymm (closure_le L |>.mpr inter_subset_left) ?_
  intro x hx
  have hle : closure (TauCeti.macbeathGenerators L (Metric.ball (1 : G) (s / 2))) ≤
      (closure ((L : Set G) ∩ Metric.ball 1 s)).comap L.subtype := by
    refine closure_le _ |>.mpr ?_
    intro y hy
    obtain ⟨z, hz₁, hz₂⟩ := TauCeti.mem_macbeathGenerators.mp hy
    rw [hball, Metric.mem_ball] at hz₂
    rw [Metric.mem_ball] at hz₁
    refine subset_closure ⟨y.property, Metric.mem_ball.mpr ?_⟩
    exact (dist_triangle_left (y : G) 1 z).trans_lt (by linarith)
  exact hle (hgen.symm ▸ mem_top (x := (⟨x, hx⟩ : L)))

end Subgroup

namespace AddSubgroup

/-- If the open balls of radius `s / 2` centered at an additive subgroup of a preconnected
seminormed additive group cover the ambient group, the vectors of norm strictly less than `s`
in the subgroup generate it. -/
theorem closure_inter_ball_eq_of_forall_exists_dist_lt {E : Type*}
    [SeminormedAddGroup E] [PreconnectedSpace E] (L : AddSubgroup E) {s : ℝ}
    (hcover : ∀ x : E, ∃ y ∈ L, dist x y < s / 2) :
    closure ((L : Set E) ∩ Metric.ball 0 s) = L := by
  let : PreconnectedSpace (Multiplicative E) := ‹PreconnectedSpace E›
  apply AddSubgroup.toSubgroup.injective
  rw [AddSubgroup.toSubgroup_closure]
  exact L.toSubgroup.closure_inter_ball_eq_of_forall_exists_dist_lt hcover

end AddSubgroup
