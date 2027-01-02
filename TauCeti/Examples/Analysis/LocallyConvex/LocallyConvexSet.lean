/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import TauCeti.Analysis.LocallyConvex.LocallyConvexSet
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Topology.Closure.DenseInterior

/-!
# Worked examples: locally convex sets and dense interior in the plane

The theorem `TauCeti.IsLocallyConvexSet.span_feasible_eq_top` concerns locally convex sets with
dense interior. Two subsets of `ℝ²` show that these conditions are independent and what happens
without dense interior.

* The complement of the open third quadrant has dense interior
  (`TauCeti.compl_thirdQuadrant_subset_closure_interior`) and is not locally convex
  (`TauCeti.not_isLocallyConvexSet_compl_thirdQuadrant`): it contains `(ε, -2 ε)` and
  `(-2 ε, ε)` but not their midpoint `(-ε/2, -ε/2)`, for every `ε > 0`.
* The segment `[0, 1] × {0}` is convex, hence locally convex, and at each of its points the
  feasible directions span only the line `ℝ × {0}` (`TauCeti.span_feasible_Icc_prod_singleton`).
-/

public section

open Filter Set Topology

namespace TauCeti

/-- The complement of the open third quadrant in the plane has dense interior. -/
theorem compl_thirdQuadrant_subset_closure_interior :
    (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ))ᶜ ⊆ closure (interior (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ))ᶜ) := by
  have hIci : Ici (0 : ℝ) ⊆ closure (interior (Ici 0)) := by
    rw [interior_Ici, closure_Ioi]
  have huniv : (univ : Set ℝ) ⊆ closure (interior univ) := by
    rw [interior_univ, closure_univ]
  rw [compl_prod_eq_union, compl_Iio]
  exact union_subset
    ((prod_subset_closure_interior hIci huniv).trans
      (closure_mono (interior_mono subset_union_left)))
    ((prod_subset_closure_interior huniv hIci).trans
      (closure_mono (interior_mono subset_union_right)))

/-- The complement of the open third quadrant in the plane is not locally convex: the origin has no
convex neighbourhood in it. -/
theorem not_isLocallyConvexSet_compl_thirdQuadrant :
    ¬IsLocallyConvexSet ℝ (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ))ᶜ := by
  intro h
  obtain ⟨t, hts, ht, htc⟩ := isLocallyConvexSet_iff.mp h (0, 0) (by simp)
  have hlim (a b : ℝ) (hab : 0 ≤ a ∨ 0 ≤ b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ε * a, ε * b) ∈ t := by
    have hc : Tendsto (fun ε : ℝ ↦ (ε * a, ε * b)) (𝓝[>] 0) (𝓝 (0, 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine tendsto_nhdsWithin_iff.mpr ⟨hc, ?_⟩ ht
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa [mul_neg_iff, hε, hε.le, hε.not_gt, imp_iff_not_or] using hab
  obtain ⟨ε, ⟨h₁, h₂⟩, hε : 0 < ε⟩ :=
    (((hlim 1 (-2) (by simp)).and (hlim (-2) 1 (by simp))).and self_mem_nhdsWithin).exists
  have hmid := hts (htc h₁ h₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num))
  simp only [one_div, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hmid
  exact hmid ⟨mem_Iio.mpr (by linarith [hε]), mem_Iio.mpr (by linarith [hε])⟩

/-- At each point of the segment `[0, 1] × {0}` in the plane, the feasible directions span the line
`ℝ × {0}`. This convex set does not have dense interior, and the conclusion of
`TauCeti.IsLocallyConvexSet.span_feasible_eq_top` fails for it. -/
theorem span_feasible_Icc_prod_singleton {x : ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) :
    Submodule.span ℝ {v : ℝ × ℝ | ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ ε → x + t • v ∈ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}} =
      Submodule.prod ⊤ ⊥ := by
  obtain ⟨a, b⟩ := x
  obtain ⟨⟨ha₀, ha₁⟩, rfl⟩ : (0 ≤ a ∧ a ≤ 1) ∧ b = 0 := by simpa using hx
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro ⟨v, w⟩ ⟨ε, hε, h⟩
    have := (h ε hε.le le_rfl).2
    simpa [hε.ne'] using this
  -- One of the two directions along the segment is feasible, and it spans the line.
  · obtain ⟨c, hc, hfeas⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ ε → (a, (0 : ℝ)) + t • (c, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} := by
      rcases ha₁.lt_or_eq with ha | rfl
      · refine ⟨1, one_ne_zero, 1 - a, sub_pos.mpr ha, fun t ht₀ ht₁ ↦ ?_⟩
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero,
          mem_prod, mem_Icc, mem_singleton_iff, and_true]
        constructor <;> linarith
      · refine ⟨-1, by norm_num, 1, one_pos, fun t ht₀ ht₁ ↦ ?_⟩
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero,
          mem_prod, mem_Icc, mem_singleton_iff, and_true]
        constructor <;> linarith
    rintro ⟨r, w⟩ hrw
    obtain rfl : w = 0 := (Submodule.mem_bot ℝ).mp (Submodule.mem_prod.mp hrw).2
    have hr : (r, (0 : ℝ)) = (r / c) • (c, (0 : ℝ)) := by simp [hc]
    rw [hr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hfeas)

end TauCeti
