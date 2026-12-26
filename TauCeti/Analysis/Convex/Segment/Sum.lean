/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Segment.Basic

/-!
# Minkowski sums with segments

Set identities for the Minkowski sum `K + r • [0, v]` of a set with a dilated segment, and the
fact that the closed unit ball of a finite-dimensional real normed space lies in a Minkowski sum of
finitely many centred segments.

For `r ≥ 0`, a point `x` lies in `K + r • [0, v]` exactly when `x - α • v ∈ K` for some
`α ∈ [0, r]`. Reading Minkowski sums this way, for `s, r ≥ 0` the sets `K + s • [0, v]` and
`s • v + (K + r • [0, v])` have union `K + (s + r) • [0, v]`, and, when `K` is convex,
intersection `s • v + K`. A general segment is a translate of one starting at `0`:
`K + t • [u, v] = t • u + (K + t • [0, v - u])`. The identities for `[0, v]` are stated over a
linear ordered field: over `ℤ` a segment has no interior points, and they fail. The translation
identity holds over any partially ordered semiring.

For the ball, write each vector in a basis `b` of `E`. Its coordinates are bounded by the operator
norm `c` of the coordinate map, so the closed unit ball lies in the zonotope
`∑ i, [-c • b i, c • b i]`.

## Main results

* `TauCeti.mem_add_smul_segment_zero_left_iff`:
  `x ∈ K + r • [0, v] ↔ ∃ α ∈ [0, r], x - α • v ∈ K`.
* `Set.add_smul_segment_zero_left_union_vadd`:
  `(K + s • [0, v]) ∪ (s • v + (K + r • [0, v])) = K + (s + r) • [0, v]`.
* `Convex.add_smul_segment_zero_left_inter_vadd`:
  `(K + s • [0, v]) ∩ (s • v + (K + r • [0, v])) = s • v + K` for convex `K`.
* `Set.add_smul_segment_eq_vadd`: `K + t • [u, v] = t • u + (K + t • [0, v - u])`.
* `TauCeti.exists_closedBall_subset_sum_segment`: the closed unit ball of a finite-dimensional real
  normed space lies in a Minkowski sum of `finrank` centred segments.
-/

public section

open Metric Module Set
open scoped Pointwise

/-- `K + t • [u, v]` is the translate by `t • u` of `K + t • [0, v - u]`. -/
theorem Set.add_smul_segment_eq_vadd {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (K : Set E) (t : 𝕜) (u v : E) :
    K + t • segment 𝕜 u v = (t • u) +ᵥ (K + t • segment 𝕜 0 (v - u)) := by
  -- With `a + b = 1`, `a • u + b • v = u + b • (v - u)`.
  have key {a b : 𝕜} (hab : a + b = 1) : a • u + b • v = u + b • (v - u) := by
    calc a • u + b • v = (a + b) • u + b • v - b • u := by rw [add_smul]; abel
      _ = u + b • (v - u) := by rw [hab, one_smul, smul_sub]; abel
  have h : segment 𝕜 u v = u +ᵥ segment 𝕜 0 (v - u) := by
    ext x
    simp only [mem_vadd_set, segment, mem_ofPred_eq, smul_zero, zero_add, vadd_eq_add]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, (key hab).symm⟩
    · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      exact ⟨a, b, ha, hb, hab, key hab⟩
  rw [h, ← add_vadd_comm]
  congr 1
  simp only [← image_vadd, vadd_eq_add, ← singleton_add, smul_add, smul_set_singleton]

section Segment

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

/-- For `r ≥ 0`, a point lies in `K + r • [0, v]` exactly when `x - α • v ∈ K` for some
`α ∈ [0, r]`. -/
theorem TauCeti.mem_add_smul_segment_zero_left_iff {K : Set E} {r : 𝕜} (hr : 0 ≤ r) (v x : E) :
    x ∈ K + r • segment 𝕜 0 v ↔ ∃ α ∈ Icc 0 r, x - α • v ∈ K := by
  have h₁ : r • segment 𝕜 (0 : E) v = segment 𝕜 0 (r • v) := by
    convert image_segment 𝕜 (LinearMap.lsmul 𝕜 E r).toAffineMap 0 v using 1
    · ext
      simp [mem_smul_set]
    · simp
  have h₂ : segment 𝕜 0 (r • v) = (· • v) '' Icc 0 r := by
    rw [← segment_eq_Icc hr]
    simpa using (image_segment 𝕜 ((LinearMap.id : 𝕜 →ₗ[𝕜] 𝕜).smulRight v).toAffineMap 0 r).symm
  rw [h₁, h₂]
  simp only [mem_add, mem_image]
  constructor
  · rintro ⟨k, hk, _, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, by simpa using hk⟩
  · rintro ⟨α, hα, hx⟩
    exact ⟨_, hx, _, ⟨α, hα, rfl⟩, sub_add_cancel x _⟩

/-- For `s, r ≥ 0`, the union of `K + s • [0, v]` and `s • v + (K + r • [0, v])` is
`K + (s + r) • [0, v]`. -/
theorem Set.add_smul_segment_zero_left_union_vadd (K : Set E) (v : E) {s r : 𝕜} (hs : 0 ≤ s)
    (hr : 0 ≤ r) :
    (K + s • segment 𝕜 0 v) ∪ ((s • v) +ᵥ (K + r • segment 𝕜 0 v)) =
      K + (s + r) • segment 𝕜 0 v := by
  ext x
  rw [mem_union, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    TauCeti.mem_add_smul_segment_zero_left_iff hs, TauCeti.mem_add_smul_segment_zero_left_iff hr,
    TauCeti.mem_add_smul_segment_zero_left_iff (add_nonneg hs hr)]
  constructor
  · rintro (⟨α, ⟨h₀, h₁⟩, h⟩ | ⟨α, ⟨h₀, h₁⟩, h⟩)
    · exact ⟨α, ⟨h₀, by linarith⟩, h⟩
    · refine ⟨s + α, ⟨by linarith, by linarith⟩, ?_⟩
      convert h using 1
      rw [add_smul]
      abel
  · rintro ⟨α, ⟨h₀, h₁⟩, h⟩
    rcases le_total α s with hαs | hαs
    · exact Or.inl ⟨α, ⟨h₀, hαs⟩, h⟩
    · refine Or.inr ⟨α - s, ⟨by linarith, by linarith⟩, ?_⟩
      convert h using 1
      rw [sub_smul]
      abel

/-- For a convex `K` and `s, r ≥ 0`, the intersection of `K + s • [0, v]` and
`s • v + (K + r • [0, v])` is `s • v + K`. -/
theorem Convex.add_smul_segment_zero_left_inter_vadd {K : Set E} (hKc : Convex 𝕜 K) (v : E)
    {s r : 𝕜} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (K + s • segment 𝕜 0 v) ∩ ((s • v) +ᵥ (K + r • segment 𝕜 0 v)) = (s • v) +ᵥ K := by
  ext x
  rw [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    TauCeti.mem_add_smul_segment_zero_left_iff hs, TauCeti.mem_add_smul_segment_zero_left_iff hr,
    neg_add_eq_sub]
  constructor
  · rintro ⟨⟨α, ⟨_, hαs⟩, hα⟩, ⟨β, ⟨hβ, _⟩, h⟩⟩
    -- The parameters `γ` with `x - γ • v ∈ K` form an interval containing `α ≤ s ≤ s + β`.
    have hI : Convex 𝕜 {γ : 𝕜 | x - γ • v ∈ K} := by
      intro γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab
      simp only [mem_ofPred_eq, smul_eq_mul] at hγ₁ hγ₂ ⊢
      convert hKc hγ₁ hγ₂ ha hb hab using 1
      obtain rfl : b = 1 - a := by linarith
      module
    have hsβ : s + β ∈ {γ : 𝕜 | x - γ • v ∈ K} := by
      simpa only [mem_ofPred_eq, add_smul, sub_sub] using h
    exact (convex_iff_ordConnected.1 hI).out hα hsβ ⟨hαs, by linarith⟩
  · intro h
    exact ⟨⟨s, ⟨hs, le_rfl⟩, h⟩, ⟨0, ⟨le_rfl, hr⟩, by simpa using h⟩⟩

end Segment

namespace TauCeti

/-- In a finite-dimensional real normed space, finitely many centred segments have a Minkowski sum
containing the closed unit ball. -/
theorem exists_closedBall_subset_sum_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ w : Fin (finrank ℝ E) → E, closedBall (0 : E) 1 ⊆ ∑ i, segment ℝ (-w i) (w i) := by
  set b := finBasis ℝ E
  set c := ‖b.equivFunL.toContinuousLinearMap‖
  refine ⟨fun i ↦ c • b i, fun u hu ↦ ?_⟩
  rw [← b.sum_repr u]
  refine finsetSum_mem_finsetSum _ _ _ fun i _ ↦ ?_
  -- Each coordinate of `u` lies in `[-c, c]`.
  have hr : b.repr u i ∈ closedBall (0 : ℝ) c := by
    rw [mem_closedBall, dist_zero_right]
    calc ‖b.repr u i‖ = ‖b.equivFunL u i‖ := by simp
      _ ≤ ‖b.equivFunL u‖ := norm_le_pi_norm _ i
      _ ≤ c * ‖u‖ := b.equivFunL.toContinuousLinearMap.le_opNorm u
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) (norm_nonneg _)
      _ = c := mul_one c
  rw [Real.closedBall_eq_segment (norm_nonneg _), zero_sub, zero_add, segment_eq_uIcc] at hr
  simpa using add_smul_mem_segment (p := (0 : E)) (v := b i) hr

end TauCeti
