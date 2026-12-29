/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Gauge.Finite
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import Mathlib.Tactic.TypeStar

/-!
# Half-space normalization for convex polyhedra

An absorbent convex polyhedron can be written using continuous linear inequalities with
right-hand side one. This description lets `TauCeti.gauge_setOf_forall_le_one` compute the gauge.

## Main result

* `TauCeti.IsConvexPolyhedron.exists_eq_setOf_forall_le_one` normalizes the half-spaces.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P : Set E}

/-- An absorbent convex polyhedron is cut out by finitely many continuous linear
inequalities with right-hand side one. -/
theorem IsConvexPolyhedron.exists_eq_setOf_forall_le_one (hP : IsConvexPolyhedron P)
    (habs : Absorbent ℝ P) :
    ∃ n, ∃ L : Fin n → E →L[ℝ] ℝ, P = {x | ∀ i, L i x ≤ 1} := by
  obtain ⟨n, g, rfl⟩ := isConvexPolyhedron_iff.mp hP
  have hgzero : ∀ i, g i 0 ≤ 0 := by
    simpa only [Set.mem_ofPred_eq] using habs.zero_mem
  have hgdecomp (i : Fin n) :
      ((g i).toAffineMap.linear : E → ℝ) = ⇑(g i) - fun _ => g i 0 := by
    simpa only [ContinuousAffineMap.coe_toAffineMap] using (g i).toAffineMap.decomp'
  have hglinear (i : Fin n) (x : E) : (g i).toAffineMap.linear x = g i x - g i 0 := by
    simpa only [Pi.sub_apply] using congrFun (hgdecomp i) x
  have hgcont (i : Fin n) : Continuous ((g i).toAffineMap.linear : E → ℝ) := by
    rw [hgdecomp i]
    exact (g i).continuous.sub continuous_const
  have hvanish (i : Fin n) (hi : g i 0 = 0) (x : E) : g i x = 0 := by
    have hlin (y : E) : g i y = (g i).toAffineMap.linear y := by
      rw [hglinear, hi, sub_zero]
    have hnonpos (y : E) : g i y ≤ 0 := by
      obtain ⟨r, hr, hy⟩ := habs.gauge_set_nonempty (x := y)
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Set.mem_ofPred_eq] at hy
      simpa only [hlin, map_smul, smul_eq_mul, inv_mul_le_iff₀ hr, mul_zero] using hy i
    refine le_antisymm (hnonpos x) (neg_nonpos.mp ?_)
    simpa only [hlin, map_neg] using hnonpos (-x)
  let L (i : Fin n) : E →L[ℝ] ℝ :=
    (-g i 0)⁻¹ • (⟨(g i).toAffineMap.linear, hgcont i⟩ : E →L[ℝ] ℝ)
  have hL (i : Fin n) (x : E) : L i x = (-g i 0)⁻¹ * (g i x - g i 0) := by
    simp only [L, smul_apply, ContinuousLinearMap.coe_mk',
      smul_eq_mul, hglinear]
  refine ⟨n, L, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  by_cases hi : g i 0 = 0
  · simp [hL, hi, hvanish i hi x]
  · have hpos : 0 < -g i 0 := neg_pos.mpr ((hgzero i).lt_of_ne hi)
    rw [hL, inv_mul_le_one₀ hpos, sub_le_iff_le_add, neg_add_cancel]

end TauCeti
