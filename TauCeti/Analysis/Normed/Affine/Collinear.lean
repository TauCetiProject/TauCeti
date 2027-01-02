/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Collinear sets in normed spaces

A collinear set in a real normed affine space lies on a line `{r • e +ᵥ p}` whose direction `e` is a
unit vector. A set with at most one point lies on a line in every direction, so the direction space
has to be nontrivial.

A nonempty compact convex collinear set is a segment, between two of its points at the greatest
distance. In a plane, the convex sets that are not collinear are those with nonempty interior.

## Main results

* `Collinear.exists_norm_eq_one_and_forall_eq_smul_vadd`: the unit direction of a collinear set.
* `Collinear.exists_eq_segment`: a nonempty compact convex collinear set is a segment.
* `Convex.interior_nonempty_iff_not_collinear`: a convex set in a plane has nonempty interior
  exactly when it is not collinear.
-/

public section

/-- A collinear set lies on a line through any given one of its points, whose direction is a unit
vector. -/
theorem Collinear.exists_norm_eq_one_and_forall_eq_smul_vadd {V P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nontrivial V] [AddTorsor V P] {s : Set P} (hs : Collinear ℝ s) {p : P}
    (hp : p ∈ s) : ∃ e : V, ‖e‖ = 1 ∧ ∀ q ∈ s, ∃ r : ℝ, q = r • e +ᵥ p := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp).1 hs
  rcases eq_or_ne v 0 with rfl | hv0
  · obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
    refine ⟨e, he, fun q hq ↦ ⟨0, ?_⟩⟩
    obtain ⟨r, hr⟩ := hv q hq
    simpa using hr
  · refine ⟨(‖v‖⁻¹ : ℝ) • v, norm_smul_inv_norm hv0, fun q hq ↦ ?_⟩
    obtain ⟨r, hr⟩ := hv q hq
    refine ⟨r * ‖v‖, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), mul_one, hr]

/-- A nonempty compact convex collinear set in a real normed space is a segment. -/
theorem Collinear.exists_eq_segment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Collinear ℝ s) (hc : Convex ℝ s) (hk : IsCompact s) (hne : s.Nonempty) :
    ∃ x ∈ s, ∃ y ∈ s, s = segment ℝ x y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hk.exists_mem_diam_eq_dist hne
  refine ⟨x, hx, y, hy, (hc.segment_subset hx hy).antisymm' fun z hz ↦ ?_⟩
  have hd {p q : V} (hp : p ∈ s) (hq : q ∈ s) : dist p q ≤ dist x y :=
    hxy ▸ Metric.dist_le_diam_of_mem hk.isBounded hp hq
  rw [mem_segment_iff_wbtw]
  -- If `z` were beyond `x` or `y`, it would be further from the other endpoint than `diam s`.
  rcases (hs.subset (show {x, y, z} ⊆ s by
    simp [Set.insert_subset_iff, hx, hy, hz])).wbtw_or_wbtw_or_wbtw with h | h | h
  · obtain rfl : y = z := dist_le_zero.1 (by linarith [h.dist_add_dist, hd hx hz])
    exact h
  · exact h.symm
  · obtain rfl : z = x := dist_le_zero.1 (by linarith [h.dist_add_dist, hd hz hy])
    exact wbtw_self_left ℝ _ _

/-- In a two-dimensional real normed space, a convex set has nonempty interior exactly when it is
not collinear. -/
theorem Convex.interior_nonempty_iff_not_collinear {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {s : Set V} (hs : Convex ℝ s) (hV : Module.finrank ℝ V = 2) :
    (interior s).Nonempty ↔ ¬Collinear ℝ s := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [hs.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial,
    collinear_iff_finrank_le_one, not_le]
  refine ⟨fun h ↦ by rw [h, finrank_top]; omega, fun h ↦ Submodule.eq_top_of_finrank_eq ?_⟩
  have := Submodule.finrank_le (vectorSpan ℝ s)
  omega
