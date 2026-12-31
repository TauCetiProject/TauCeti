/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Module.WeakSpace.FixedPoint
import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# The Ryll-Nardzewski theorem for the coordinate swap of `ℂ²`

The powers of the coordinate swap of `ℂ²` form a semigroup of linear isometries preserving the
segment from `(1, 0)` to `(0, 1)`, so the Ryll-Nardzewski theorem
(`TauCeti.exists_mem_forall_apply_eq_of_antilipschitzWith`) gives a common fixed point on the
segment. The only one is the midpoint `(1/2, 1/2)`.
-/

public section

open Set

namespace TauCeti.Examples.RyllNardzewski

/-- The coordinate swap of `ℂ²`. -/
noncomputable abbrev swap : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)

/-- The segment from `(1, 0)` to `(0, 1)` in `ℂ²`. -/
noncomputable abbrev seg : Set (ℂ × ℂ) := segment ℝ (1, 0) (0, 1)

theorem isometry_swap : Isometry swap :=
  AddMonoidHomClass.isometry_of_norm swap fun x ↦ by simp [Prod.norm_def, max_comm]

theorem mapsTo_swap : MapsTo swap seg seg := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  exact ⟨b, a, hb, ha, by linarith, by simp⟩

/-- The powers of the swap have a common fixed point on the segment, by the Ryll-Nardzewski
theorem. -/
theorem exists_fixedPoint : ∃ x ∈ seg, ∀ n : Multiplicative ℕ, powersHom _ swap n x = x := by
  refine exists_mem_forall_apply_eq_of_antilipschitzWith (powersHom _ swap) (C := 1) (fun n ↦ ?_)
    ?_ (convex_segment _ _) ⟨_, left_mem_segment ℝ _ _⟩ fun n ↦ ?_
  · rw [powersHom_apply, FunLike.coe_pow_eq_iterate]
    exact (isometry_swap.iterate _).antilipschitzWith
  · exact (isCompact_segment ℝ _ _).image (toWeakSpaceCLM ℂ _).continuous
  · rw [powersHom_apply, FunLike.coe_pow_eq_iterate]
    exact mapsTo_swap.iterate _

/-- The only fixed point of the swap on the segment is the midpoint. -/
theorem eq_midpoint {x : ℂ × ℂ} (hx : x ∈ seg) (hfix : swap x = x) : x = (1 / 2, 1 / 2) := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx
  have h : b = a := by simpa using congrArg Prod.fst hfix
  obtain rfl : a = 1 / 2 := by linarith
  subst h
  simp

end TauCeti.Examples.RyllNardzewski
