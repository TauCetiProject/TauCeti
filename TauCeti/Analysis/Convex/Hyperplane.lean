/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.Width

/-!
# Hyperplanes and the sets they hit

A hyperplane of a real inner product space `E` is described by parameters `p = (u, τ) ∈ E × ℝ`,
as `hyperplane p = {x | ⟪x, u⟫ = τ}`; for `u = 0` this is the whole space or empty. This file
describes the parameters of the hyperplanes that hit a given set `K`.

For a compact `K` these parameters form a closed set. For a bounded convex `K` and fixed `u`, the
offsets `τ` of the hyperplanes hitting `K` form an interval with endpoints `-h_K(-u)` and `h_K(u)`
(`h_K` the support function `Set.realSupportFunction`), whose length is the width `w_K(u)`
(`Set.widthFunction`).

## Main definitions

* `TauCeti.hyperplane`: the hyperplane `{x | ⟪x, u⟫ = τ}` with parameters `(u, τ)`.

## Main results

* `TauCeti.isClosed_setOf_hyperplane_inter_nonempty`: the parameters of the hyperplanes hitting a
  compact set form a closed set.
* `TauCeti.setOf_hyperplane_inter_nonempty_subset_Icc`,
  `TauCeti.Ioo_subset_setOf_hyperplane_inter_nonempty`: the offsets of the hyperplanes with normal
  vector `u` hitting a bounded convex `K` lie between the open and the closed interval with
  endpoints `-h_K(-u)` and `h_K(u)`.
* `TauCeti.volume_setOf_hyperplane_inter_nonempty`: the set of these offsets has length `w_K(u)`.
-/

public section

noncomputable section

open Bornology MeasureTheory Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- The hyperplane `{x | ⟪x, u⟫ = τ}` with parameters `p = (u, τ)`. -/
def hyperplane (p : E × ℝ) : Set E :=
  {x | ⟪x, p.1⟫ = p.2}

/-- Membership in a hyperplane. -/
@[simp] theorem mem_hyperplane {p : E × ℝ} {x : E} : x ∈ hyperplane p ↔ ⟪x, p.1⟫ = p.2 :=
  Iff.rfl

/-- The parameters of the hyperplanes hitting a compact set form a closed set. -/
theorem isClosed_setOf_hyperplane_inter_nonempty (hK : IsCompact K) :
    IsClosed {p : E × ℝ | (hyperplane p ∩ K).Nonempty} := by
  have := isCompact_iff_compactSpace.1 hK
  have hS : {p : E × ℝ | (hyperplane p ∩ K).Nonempty} =
      Prod.fst '' {q : (E × ℝ) × K | ⟪(q.2 : E), q.1.1⟫ = q.1.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_image, Prod.exists, Subtype.exists, exists_and_right,
      exists_eq_right, inter_nonempty, mem_hyperplane]
    exact ⟨fun ⟨x, hx, hxK⟩ ↦ ⟨x, hxK, hx⟩, fun ⟨x, hxK, hx⟩ ↦ ⟨x, hx, hxK⟩⟩
  rw [hS]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_eq (by fun_prop) (by fun_prop))

/-- The offsets `τ` of the hyperplanes with normal vector `u` hitting a bounded set `K` lie in
`[-h_K(-u), h_K(u)]`. -/
theorem setOf_hyperplane_inter_nonempty_subset_Icc (hK : IsBounded K) (u : E) :
    {τ : ℝ | (hyperplane (u, τ) ∩ K).Nonempty} ⊆
      Icc (-realSupportFunction K (-u)) (realSupportFunction K u) := by
  rintro τ ⟨x, hx, hxK⟩
  obtain rfl : ⟪x, u⟫ = τ := mem_hyperplane.1 hx
  have h := le_realSupportFunction hxK (hK.image_inner (-u)).bddAbove
  rw [inner_neg_right] at h
  exact ⟨neg_le.mp h, le_realSupportFunction hxK (hK.image_inner u).bddAbove⟩

/-- Every offset `τ` in `(-h_K(-u), h_K(u))` is that of a hyperplane with normal vector `u` hitting
the bounded convex set `K`. -/
theorem Ioo_subset_setOf_hyperplane_inter_nonempty (hK : IsBounded K) (hKc : Convex ℝ K) (u : E) :
    Ioo (-realSupportFunction K (-u)) (realSupportFunction K u) ⊆
      {τ : ℝ | (hyperplane (u, τ) ∩ K).Nonempty} := by
  rintro τ ⟨hl, hr⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp only [realSupportFunction_empty, neg_zero] at hl hr
    exact absurd hr hl.not_gt
  obtain ⟨x, hxK, hx⟩ : ∃ x ∈ K, τ < ⟪x, u⟫ := by
    by_contra! h
    exact hr.not_ge ((realSupportFunction_le_iff hne (hK.image_inner u).bddAbove).2 h)
  obtain ⟨y, hyK, hy⟩ : ∃ y ∈ K, ⟪y, u⟫ < τ := by
    by_contra! h
    refine (neg_lt.mp hl).not_ge
      ((realSupportFunction_le_iff hne (hK.image_inner (-u)).bddAbove).2 fun y hy ↦ ?_)
    rw [inner_neg_right]
    exact neg_le_neg (h y hy)
  have hconv : Convex ℝ ((innerₛₗ ℝ).flip u '' K) := hKc.linear_image _
  obtain ⟨z, hzK, hz⟩ := hconv.ordConnected.out (mem_image_of_mem _ hyK) (mem_image_of_mem _ hxK)
    (by simpa using ⟨hy.le, hx.le⟩ : τ ∈ Icc _ _)
  exact ⟨z, by simpa using hz, hzK⟩

/-- For a fixed normal vector `u`, the offsets `τ` of the hyperplanes hitting a bounded convex
set `K` form a set of length the width `w_K(u)`. -/
theorem volume_setOf_hyperplane_inter_nonempty (hK : IsBounded K) (hKc : Convex ℝ K) (u : E) :
    volume {τ : ℝ | (hyperplane (u, τ) ∩ K).Nonempty} = ENNReal.ofReal (widthFunction K u) := by
  rw [widthFunction_def, ← sub_neg_eq_add]
  refine le_antisymm ?_ ?_
  · rw [← Real.volume_Icc]
    exact measure_mono (setOf_hyperplane_inter_nonempty_subset_Icc hK u)
  · rw [← Real.volume_Ioo]
    exact measure_mono (Ioo_subset_setOf_hyperplane_inter_nonempty hK hKc u)

end TauCeti
