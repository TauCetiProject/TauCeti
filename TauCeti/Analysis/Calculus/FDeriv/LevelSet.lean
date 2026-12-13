/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Topology.Order.LocalExtr

/-!
# Boundaries of regular scalar superlevel sets

On a real topological vector space, a real-valued function whose Fréchet derivative does not vanish
on a level `{x | u x = t}` has no local maxima there. Consequently, when `{x | t ≤ u x}` is closed,
the closure of the strict superlevel set `{x | t < u x}` is `{x | t ≤ u x}`, and when in addition
`{x | t < u x}` is open, its frontier is the level set `{x | u x = t}`. This identifies the
boundary of domains selected by regular values without requiring a norm, global continuity, or a
choice of normal vector field.

A differentiable real function that takes a value above `a` and a value at most `a` has a point
of the band `a < u < b` at which its derivative does not vanish
(`Differentiable.exists_fderiv_ne_zero_of_le_of_lt`): otherwise it is locally constant on the
band, so one of its levels inside the band is open and closed.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {u : E → ℝ} {t : ℝ}

/-- The closure of a strict superlevel set is the non-strict superlevel set if `{x | t ≤ u x}` is
closed and the derivative is nonzero everywhere on the level `{x | u x = t}`. -/
theorem closure_setOf_lt_eq_of_fderiv_ne_zero (hclosed : IsClosed {x | t ≤ u x})
    (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) :
    closure {x | t < u x} = {x | t ≤ u x} := by
  refine closure_setOf_lt_eq_iff.2 ⟨hclosed, fun x hx hmax ↦ hreg x hx ?_⟩
  have hd := (differentiableAt_of_fderiv_ne_zero (hreg x hx)).hasFDerivAt
  ext v
  -- Restrict to the line through x in direction v and apply Fermat's theorem there.
  apply hmax.hasLineDerivAt_eq_zero (b := v)
  rw [hasLineDerivAt_iff_tendsto_slope_zero]
  simpa only [inv_inv] using hd.lim v (c := fun r : ℝ ↦ r⁻¹) tendsto_norm_inv_nhdsNE_zero_atTop

/-- The frontier of a strict superlevel set is its level set if `{x | t < u x}` is open,
`{x | t ≤ u x}` is closed, and the derivative is nonzero everywhere on the level
`{x | u x = t}`. -/
theorem frontier_setOf_lt_eq_of_fderiv_ne_zero (hopen : IsOpen {x | t < u x})
    (hclosed : IsClosed {x | t ≤ u x}) (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) :
    frontier {x | t < u x} = {x | u x = t} := by
  rw [frontier_setOf_lt_eq_iff, ← closure_setOf_lt_eq_iff]
  exact ⟨hopen, closure_setOf_lt_eq_of_fderiv_ne_zero hclosed hreg⟩

end TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}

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
