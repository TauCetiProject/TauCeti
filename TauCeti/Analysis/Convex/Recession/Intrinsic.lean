/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Recession.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Recession directions and the intrinsic frontier

A half-line from a point of a closed convex set stays in the set exactly when its direction is a
recession direction. So a half-line from an intrinsic interior point, within the affine span of the
set, meets the intrinsic frontier as soon as its direction is not a recession direction. This holds
in every real topological vector space.

## Main results

* `Convex.exists_add_smul_mem_intrinsicFrontier`: from an intrinsic interior point of a closed
  convex set, a half-line within its affine span whose direction is not a recession direction
  meets the intrinsic frontier.
-/

public section

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {K : Set E} {x w : E}

/-- Let `x` be an intrinsic interior point of a closed convex set `K`, and let `w` be a vector of
the vector span of `K` that is not a recession direction of `K`. Then the open half-line from `x` in
the direction `w` meets the intrinsic frontier of `K`. -/
theorem Convex.exists_add_smul_mem_intrinsicFrontier (hK : Convex ℝ K) (hKc : IsClosed K)
    (hx : x ∈ intrinsicInterior ℝ K) (hw : w ∈ vectorSpan ℝ K) (hwr : w ∉ recessionCone ℝ K) :
    ∃ t : ℝ, 0 < t ∧ x + t • w ∈ intrinsicFrontier ℝ K := by
  have hxK : x ∈ K := intrinsicInterior_subset hx
  -- the half-line from `x` leaves `K` at some parameter `r`
  obtain ⟨r, hr, hrK⟩ : ∃ r : ℝ, 0 ≤ r ∧ x + r • w ∉ K := by
    by_contra! h
    rw [← SetLike.mem_coe, hK.recessionCone_eq_asymptoticCone hKc ⟨x, hxK⟩] at hwr
    exact hwr (TauCeti.mem_asymptoticCone_of_forall_add_smul_mem h)
  -- start from a point `x + ε • -w` of `K` a little behind `x`
  have hw' : -w ∈ (affineSpan ℝ K).direction := by
    rw [direction_affineSpan]
    exact neg_mem hw
  obtain ⟨ε, hεK, hε⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hw')
    |>.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hε : 0 < ε := hε
  have hline (t : ℝ) : AffineMap.lineMap (x + ε • -w) x t = x + ((t - 1) * ε) • w := by
    rw [AffineMap.lineMap_apply_module']
    module
  have hb : BddAbove {t : ℝ | AffineMap.lineMap (x + ε • -w) x t ∈ K} := by
    refine ⟨1 + r / ε, fun t ht ↦ ?_⟩
    rw [mem_ofPred_eq, hline] at ht
    by_contra! hlt
    have hrt : r < (t - 1) * ε := (div_lt_iff₀ hε).1 (by linarith)
    have hpos : 0 < (t - 1) * ε := hr.trans_lt hrt
    have := hK.add_smul_mem hxK ht ⟨div_nonneg hr hpos.le, (div_le_one hpos).2 hrt.le⟩
    rw [smul_smul, div_mul_cancel₀ _ hpos.ne'] at this
    exact hrK this
  obtain ⟨T, hT, hTf⟩ := hKc.exists_lineMap_mem_intrinsicFrontier hεK hxK hb
  rw [hline] at hTf
  refine ⟨(T - 1) * ε, mul_pos (sub_pos.2 (hT.lt_of_ne' ?_)) hε, hTf⟩
  rintro rfl
  rw [← hKc.sdiff_intrinsicInterior] at hTf
  exact hTf.2 (by simpa using hx)
