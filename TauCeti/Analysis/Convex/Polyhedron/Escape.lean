/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Recession.Basic
import Mathlib.Topology.Order.Compact

/-!
# Escape from a convex polyhedron

Outside the recession cone, some defining inequality strictly increases along the
translation direction. Far translates of a compact set therefore miss the polyhedron
uniformly. This also applies to unbounded polyhedra and polyhedra with lineality.

Adapted from `Mei/Geometry/Convex/Polyhedron/Escape.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) at
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors.
-/

public section

open Set Filter

namespace TauCeti.IsConvexPolyhedron

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {P : Set V} {v : V}

/-- A direction outside the recession cone is positive for a continuous linear functional
bounded above on the polyhedron. -/
theorem exists_pos_bound_of_notMem_recessionCone (hP : IsConvexPolyhedron P)
    (hv : v ∉ recessionCone ℝ P) :
    ∃ (f : V →L[ℝ] ℝ) (c : ℝ), 0 < f v ∧ ∀ x ∈ P, f x ≤ c := by
  have hne : P.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, recessionCone_empty] at hv
    exact hv (by simp)
  obtain ⟨k, g, rfl⟩ := isConvexPolyhedron_iff.mp hP
  have hn : ¬∀ j, (g j).toAffineMap.linear v ≤ 0 :=
    fun hj => hv (mem_recessionCone_setOf_forall_iff hne |>.mpr hj)
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  refine ⟨(g j).contLinear, -g j 0, hj, fun x hx => ?_⟩
  have he := congrFun (g j).decomp x
  simp only [Pi.add_apply, Function.const_apply] at he
  linarith [hx j]

/-- Translating a compact set far enough in a direction outside the recession cone
makes it disjoint from the polyhedron. -/
theorem eventually_forall_notMem_add_smul (hP : IsConvexPolyhedron P)
    (hv : v ∉ recessionCone ℝ P) {K : Set V} (hK : IsCompact K) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ K, x + t • v ∉ P := by
  obtain ⟨f, c, hfv, hfP⟩ := hP.exists_pos_bound_of_notMem_recessionCone hv
  obtain ⟨b, hb⟩ := hK.bddBelow_image f.continuous.continuousOn
  filter_upwards [eventually_gt_atTop ((c - b) / f v)] with t ht x hx hmem
  have htf : c - b < t * f v := (div_lt_iff₀ hfv).mp ht
  have hbx : b ≤ f x := hb (mem_image_of_mem f hx)
  have hup := hfP (x + t • v) hmem
  simp only [map_add, map_smul, smul_eq_mul] at hup
  linarith

end TauCeti.IsConvexPolyhedron
