/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import Mathlib.Tactic.TypeStar

/-!
# Gauges of convex polyhedra

An absorbent convex polyhedron can be written using continuous linear inequalities with
right-hand side one. The gauge of such a set is the pointwise maximum of zero and the
defining linear forms.

## Main results

* `TauCeti.IsConvexPolyhedron.exists_eq_setOf_forall_le_one` normalizes the half-spaces.
* `TauCeti.gauge_setOf_forall_le_one` computes the gauge of a finite family of normalized
  half-spaces.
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
  have hglinear (i : Fin n) (x : E) : (g i).toAffineMap.linear x = g i x - g i 0 := by
    simpa only [vsub_eq_sub, sub_zero, ContinuousAffineMap.coe_toAffineMap] using
      (g i).toAffineMap.linear_apply_vsub x 0
  -- Subtracting the value at zero in the codomain preserves continuity.
  have hgcont (i : Fin n) : Continuous ((g i).toAffineMap.linear : E → ℝ) := by
    rw [funext (hglinear i)]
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

/-- The gauge of the intersection of a finite family of normalized half-spaces is the
maximum of zero and the defining linear forms. The `none` index accounts for zero, including
when the family is empty. -/
theorem gauge_setOf_forall_le_one {ι : Type*} [Fintype ι] (L : ι → E →L[ℝ] ℝ) (x : E) :
    gauge {y | ∀ i, L i y ≤ 1} x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Option ι => i.elim 0 (fun j => L j x)) := by
  set f : Option ι → ℝ := fun i => i.elim 0 (fun j => L j x)
  set m := Finset.univ.sup' Finset.univ_nonempty f
  have hm : 0 ≤ m := by
    simpa only [f, Option.elim_none] using Finset.le_sup' f (Finset.mem_univ none)
  have hmem (r : ℝ) (hr : 0 < r) : r⁻¹ • x ∈ {y | ∀ i, L i y ≤ 1} ↔ m ≤ r := by
    simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, inv_mul_le_one₀ hr, m,
      Finset.sup'_le_iff, Finset.mem_univ, true_implies, Option.forall, f,
      Option.elim_none, Option.elim_some, hr.le, true_and]
  have hradii : {r ∈ Ioi (0 : ℝ) | r⁻¹ • x ∈ {y | ∀ i, L i y ≤ 1}} = Ioi 0 ∩ Ici m := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ici]
    exact and_congr_right (hmem r)
  rw [gauge_def', hradii]
  obtain hm0 | hmpos := hm.eq_or_lt
  · rw [← hm0, inter_eq_left.2 Ioi_subset_Ici_self, csInf_Ioi]
  · rw [inter_eq_right.2 (Ici_subset_Ioi.2 hmpos), csInf_Ici]

end TauCeti
