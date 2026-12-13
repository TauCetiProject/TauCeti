/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Boundaries of regular scalar superlevel sets

A continuous real-valued function whose derivative does not vanish on a level has that level
as the frontier of its strict superlevel set, whose closure is then the non-strict superlevel
set. This identifies the boundary of domains selected by regular values without requiring a
choice of normal vector field.

A differentiable real function that takes a value above `a` and a value at most `a` has a point
of the band `a < u < b` at which its derivative does not vanish
(`Differentiable.exists_fderiv_ne_zero_of_le_of_lt`): otherwise it is locally constant on the
band, so one of its levels inside the band is open and closed.
-/

public section

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {t : ℝ}

/-- The frontier of a strict superlevel set is its level set if the derivative is nonzero
everywhere on that level. -/
theorem Continuous.frontier_setOf_lt_eq_of_fderiv_ne_zero (hu : Continuous u)
    (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) :
    frontier {x | t < u x} = {x | u x = t} := by
  apply Set.Subset.antisymm
  · intro x hx
    exact (frontier_lt_subset_eq continuous_const hu hx).symm
  · intro x (hx : u x = t)
    rw [frontier_eq_closure_inter_closure]
    refine ⟨?_, subset_closure (not_lt.mpr hx.le)⟩
    by_contra h
    rw [mem_closure_iff_frequently, not_frequently] at h
    have hmax : IsLocalMax u x := h.mono fun y hy ↦ by simpa [hx] using not_lt.1 hy
    exact hreg x hx hmax.fderiv_eq_zero

/-- The closure of a strict superlevel set is the non-strict superlevel set if the derivative is
nonzero everywhere on the level. -/
theorem Continuous.closure_setOf_lt_eq_of_fderiv_ne_zero (hu : Continuous u)
    (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) :
    closure {x | t < u x} = {x | t ≤ u x} := by
  rw [closure_eq_self_union_frontier, hu.frontier_setOf_lt_eq_of_fderiv_ne_zero hreg]
  ext x
  simp [le_iff_lt_or_eq, eq_comm]

/-- A differentiable real function on a real normed space that takes a value at most `a` and a
value above `a` has a point of the band `a < u < b` at which its derivative does not vanish. -/
theorem Differentiable.exists_fderiv_ne_zero_of_le_of_lt (hu : Differentiable ℝ u) {a b : ℝ}
    (hab : a < b) {x y : E} (hx : u x ≤ a) (hy : a < u y) :
    ∃ z, a < u z ∧ u z < b ∧ fderiv ℝ u z ≠ 0 := by
  by_contra! h
  -- A level `c` strictly inside the band and below `u y` is attained, and is open and closed.
  set c := (a + min (u y) b) / 2 with hc
  have hac : a < c := by linarith [lt_min hy hab, hc]
  have hcb : c < b := by linarith [min_le_right (u y) b, hc]
  obtain ⟨z, hz⟩ : c ∈ range u :=
    intermediate_value_univ x y hu.continuous ⟨by linarith, by linarith [min_le_left (u y) b, hc]⟩
  have hopen := (isOpen_Ioo.preimage hu.continuous).isOpen_inter_preimage_of_fderiv_eq_zero
    hu.differentiableOn (fun w hw ↦ h w hw.1 hw.2) {c}
  have hlevel : u ⁻¹' Ioo a b ∩ u ⁻¹' {c} = u ⁻¹' {c} :=
    inter_eq_right.mpr fun w hw ↦ by
      rw [mem_preimage, mem_singleton_iff] at hw
      rw [mem_preimage, hw]
      exact ⟨hac, hcb⟩
  rw [hlevel] at hopen
  rcases isClopen_iff.mp ⟨isClosed_singleton.preimage hu.continuous, hopen⟩ with h' | h'
  · exact (eq_empty_iff_forall_notMem.mp h' z) hz
  · have : u x = c := eq_univ_iff_forall.mp h' x
    linarith
