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

If a convex set `K` has nonempty interior, the hyperplanes with normal vector `u` whose offset lies
strictly between two values of `⟪·, u⟫` on `K` even hit the interior of `K`. This holds with any
continuous function in place of `⟪·, u⟫`, in any real topological vector space.

## Main definitions

* `TauCeti.hyperplane`: the hyperplane `{x | ⟪x, u⟫ = τ}` with parameters `(u, τ)`.

## Main results

* `TauCeti.exists_hyperplane_eq_setOf_continuousAffineMap_eq_zero`: a hyperplane is the zero set of
  a continuous affine function; `TauCeti.hyperplane_eq_univ_iff`: it is the whole space only for
  the parameters `(0, 0)`, if the norm is definite.
* `TauCeti.isClosed_setOf_hyperplane_inter_nonempty`: the parameters of the hyperplanes hitting a
  compact set form a closed set.
* `TauCeti.setOf_hyperplane_inter_nonempty_subset_Icc`,
  `TauCeti.Ioo_subset_setOf_hyperplane_inter_nonempty`: the offsets of the hyperplanes with normal
  vector `u` hitting a bounded convex `K` lie between the open and the closed interval with
  endpoints `-h_K(-u)` and `h_K(u)`.
* `TauCeti.volume_setOf_hyperplane_inter_nonempty`: the set of these offsets has length `w_K(u)`.
* `Convex.exists_mem_interior_eq`: a continuous function takes every value strictly between two of
  its values on a convex set with nonempty interior at an interior point.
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

/-- A hyperplane is the zero set of the continuous affine function `x ↦ ⟪x, u⟫ - τ`. -/
theorem exists_hyperplane_eq_setOf_continuousAffineMap_eq_zero (p : E × ℝ) :
    ∃ g : E →ᴬ[ℝ] ℝ, (∀ x, g x = ⟪x, p.1⟫ - p.2) ∧ hyperplane p = {x | g x = 0} :=
  ⟨(innerSL ℝ p.1).toContinuousAffineMap - ContinuousAffineMap.const ℝ E p.2,
    by intro x; simp [real_inner_comm], by
    ext x
    simp [real_inner_comm, sub_eq_zero]⟩

/-- In a real inner product space with a definite norm, the hyperplane with parameters `(u, τ)` is
the whole space exactly when `u = 0` and `τ = 0`. -/
@[simp]
theorem hyperplane_eq_univ_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : F × ℝ} : hyperplane p = univ ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext x; simp [h]⟩
  simp only [eq_univ_iff_forall, mem_hyperplane] at h
  have h2 : p.2 = 0 := by simpa using (h 0).symm
  exact Prod.ext (inner_self_eq_zero.1 ((h p.1).trans h2)) h2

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

/-- On a convex set `K` with nonempty interior in a real topological vector space, a continuous
function `f` takes every value strictly between two of its values on `K` at an interior point of
`K`. For a linear functional `f` this says which level hyperplanes `{x | f x = t}` hit the interior
of `K`. -/
theorem Convex.exists_mem_interior_eq {E α : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] {K : Set E} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) {f : E → α} (hf : Continuous f) {t : α}
    (ht₁ : ∃ x ∈ K, f x < t) (ht₂ : ∃ x ∈ K, t < f x) : ∃ x ∈ interior K, f x = t := by
  have hsub : K ⊆ closure (interior K) :=
    (hK.closure_interior_eq_closure_of_nonempty_interior hint).symm ▸ subset_closure
  obtain ⟨x, hxK, hx⟩ := ht₁
  obtain ⟨y, hyK, hy⟩ := ht₂
  obtain ⟨x', hx', hxi⟩ := mem_closure_iff.1 (hsub hxK) _ (isOpen_Iio.preimage hf) hx
  obtain ⟨y', hy', hyi⟩ := mem_closure_iff.1 (hsub hyK) _ (isOpen_Ioi.preimage hf) hy
  exact hK.interior.isPreconnected.intermediate_value hxi hyi hf.continuousOn ⟨hx'.le, hy'.le⟩
