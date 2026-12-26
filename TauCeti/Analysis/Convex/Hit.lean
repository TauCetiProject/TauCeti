/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Segment.Sum
import TauCeti.Analysis.Convex.Topology

/-!
# Testing convexity by intersections with compact sets

If a convex set hits two closed sets with convex union, it hits their intersection. For a
nonconvex closed set in a proper real seminormed space, the failure of this implication can be
witnessed by compact convex sets hit even in their interiors. This makes nonconvexity detectable
by open conditions in the Fell topology, as needed for the capacity criterion for random closed
sets (Schneider and Weil, *Stochastic and Integral Geometry*, Theorem 2.4.6).
-/

public section

open Set Metric
open scoped Pointwise

/-- A convex set meeting two closed sets with convex union meets their overlap. -/
theorem Convex.inter_inter_nonempty_of_convex_union {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {F K L : Set E}
    (hF : Convex ℝ F) (hK : IsClosed K) (hL : IsClosed L) (hKL : Convex ℝ (K ∪ L))
    (hx : (F ∩ K).Nonempty) (hy : (F ∩ L).Nonempty) : (F ∩ (K ∩ L)).Nonempty := by
  obtain ⟨x, hxF, hxK⟩ := hx
  obtain ⟨y, hyF, hyL⟩ := hy
  obtain ⟨z, ⟨hz, -⟩, hzKL⟩ := isPreconnected_closed_iff.mp (hF.inter hKL).isPreconnected
    K L hK hL inter_subset_right ⟨x, ⟨hxF, Or.inl hxK⟩, hxK⟩ ⟨y, ⟨hyF, Or.inr hyL⟩, hyL⟩
  exact ⟨z, hz, hzKL⟩

/-- A closed nonconvex set meets the interiors of two compact convex sets with convex union
while missing their intersection. -/
theorem IsClosed.exists_isCompact_convex_of_not_convex {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : Set E} (hF : IsClosed F) (hn : ¬ Convex ℝ F) :
    ∃ K L : Set E, IsCompact K ∧ Convex ℝ K ∧ IsCompact L ∧ Convex ℝ L ∧ Convex ℝ (K ∪ L) ∧
      (F ∩ interior K).Nonempty ∧ (F ∩ interior L).Nonempty ∧ Disjoint F (K ∩ L) := by
  rw [convex_iff_add_mem] at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, a, b, ha, hb, hab, hz⟩ := hn
  let v := y - x
  have hxy : b • v + x = a • x + b • y := by
    rw [eq_sub_of_add_eq hab, ← AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module']
  obtain ⟨r, hr, hmiss⟩ := nhds_basis_closedBall.mem_iff.mp (hF.isOpen_compl.mem_nhds hz)
  -- Thicken both parts of the segment by the same ball. Their overlap is exactly
  -- the ball of radius r about the missing point.
  let B := closedBall x r
  let T := fun t : ℝ ↦ B + t • segment ℝ 0 v
  have hxB : x ∈ interior B := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr)
  have hc : Convex ℝ B := convex_closedBall x r
  have ht (t : ℝ) : Convex ℝ (T t) := hc.add ((convex_segment _ _).smul t)
  have hk (t : ℝ) : IsCompact (T t) :=
    (isCompact_closedBall x r).add ((TauCeti.isCompact_segment ℝ 0 v).smul t)
  refine ⟨T b, (b • v) +ᵥ T a, hk b, ht b, (hk a).vadd _, (ht a).vadd _, ?_,
    ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩, ?_⟩
  · rw [Set.add_smul_segment_zero_left_union_vadd B v hb ha]
    exact ht _
  · exact subset_interior_add_left ⟨x, hxB, _, smul_mem_smul_set (left_mem_segment ℝ 0 v), by simp⟩
  · rw [interior_vadd]
    refine ⟨x + a • v, subset_interior_add_left (add_mem_add hxB
      (smul_mem_smul_set (right_mem_segment ℝ 0 v))), ?_⟩
    simp only [vadd_eq_add, v]
    rw [eq_sub_of_add_eq hab]
    module
  · rw [hc.add_smul_segment_zero_left_inter_vadd v hb ha, Metric.vadd_closedBall,
      vadd_eq_add, hxy]
    exact disjoint_left.mpr fun _ h hball ↦ hmiss hball h
