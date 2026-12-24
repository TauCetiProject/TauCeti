/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.LocallyClosed
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Parametrization
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz

/-!
# Hausdorff measure on an embedded submanifold of a normed space

Let `S` be a subset of a real normed space `E` that is, near each of its points, a `C^r` embedded
`k`-submanifold with `r ≥ 1` (`TauCeti.IsEmbeddedSubmanifoldAt`). It need not be closed.

* The `k`-dimensional Hausdorff measure of `S` is locally finite at the points where `S` is a
  submanifold, in particular at the points of `S`
  (`TauCeti.IsEmbeddedSubmanifoldAt.exists_mem_nhds_euclideanHausdorffMeasure_inter_lt_top`),
  although it can be infinite on compact neighbourhoods of limit points of `S` outside `S`.
* It charges every neighbourhood of every point of `S`
  (`TauCeti.IsEmbeddedSubmanifoldAt.euclideanHausdorffMeasure_inter_pos`), so `S` lies in the
  support of `μHE[k]⌞S`.
* If `E` is second countable, `S` is a countable union of images of local parametrizations
  (`TauCeti.exists_countable_cover_isLocalParametrization`), hence countably `k`-rectifiable
  (`TauCeti.countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt`).

The first two hold because a local parametrization and its retraction are Lipschitz near a point.
-/

public section

open Filter MeasureTheory Measure Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {r : ℕ∞ω} {k : ℕ} {S N : Set E} {x : E}

/-- **The Hausdorff measure of a submanifold is finite near each of its points.** -/
theorem IsEmbeddedSubmanifoldAt.exists_mem_nhds_euclideanHausdorffMeasure_inter_lt_top
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) (hr : r ≠ 0) :
    ∃ N ∈ 𝓝 x, μHE[k] (S ∩ N) < ⊤ := by
  by_cases hx : x ∈ S
  swap
  · obtain ⟨N, hN, hNS⟩ := isLocallyClosedAt_iff_exists_inter_closure_subset.1 h.isLocallyClosedAt
    have hxS : x ∉ closure S := fun hxS ↦ hx (hNS ⟨mem_of_mem_nhds hN, hxS⟩)
    exact ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hxS, by
      simp [(disjoint_compl_right_iff_subset.2 subset_closure).inter_eq]⟩
  obtain ⟨ψ, ρ, O, ε, hxO, -, hψ⟩ := h.exists_isLocalParametrization hx univ_mem
  have hρx : ρ x ∈ ball (ρ x) ε := hψ.mapsTo_retraction hxO
  have hr' : 1 ≤ r := ENat.one_le_iff_ne_zero_withTop.2 hr
  -- `ψ` is Lipschitz on a ball around `ρ x`, and a neighbourhood of `x` in `S` is in its image.
  obtain ⟨C, t, ht, hC⟩ := ((hψ.contDiffAt hρx).of_le hr').exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨O ∩ ρ ⁻¹' ball (ρ x) δ, inter_mem (hψ.isOpen_target.mem_nhds hxO)
    ((hψ.contDiffAt_retraction hxO).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)), ?_⟩
  refine (measure_mono (t := ψ '' ball (ρ x) δ)
    fun y (hy : y ∈ S ∩ (O ∩ ρ ⁻¹' ball (ρ x) δ)) ↦
      ⟨ρ y, hy.2.2, hψ.apply_retraction ⟨hy.1, hy.2.1⟩⟩).trans_lt ?_
  rw [euclideanHausdorffMeasure_lt_top_iff]
  refine ((hC.mono hδt).hausdorffMeasure_image_le k.cast_nonneg).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg k.cast_nonneg ENNReal.coe_ne_top) ?_)
  rw [← euclideanHausdorffMeasure_lt_top_iff, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact measure_ball_lt_top

/-- **The Hausdorff measure of a submanifold charges every neighbourhood of every point.** -/
theorem IsEmbeddedSubmanifoldAt.euclideanHausdorffMeasure_inter_pos
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) (hr : r ≠ 0) (hx : x ∈ S) (hN : N ∈ 𝓝 x) :
    0 < μHE[k] (S ∩ N) := by
  obtain ⟨ψ, ρ, O, ε, hxO, hON, hψ⟩ := h.exists_isLocalParametrization hx hN
  have hρx : ρ x ∈ ball (ρ x) ε := hψ.mapsTo_retraction hxO
  have hψx : ψ (ρ x) = x := hψ.apply_retraction ⟨hx, hxO⟩
  -- `ρ` is Lipschitz near `x` and maps `S ∩ N` near `x` onto a neighbourhood of `ρ x`.
  obtain ⟨C, t, ht, hC⟩ := ((hψ.contDiffAt_retraction hxO).of_le
    (ENat.one_le_iff_ne_zero_withTop.2 hr)).exists_lipschitzOnWith
  have hG : ball (ρ x) ε ∩ ψ ⁻¹' t ∈ 𝓝 (ρ x) := inter_mem (isOpen_ball.mem_nhds hρx)
    ((hψ.contDiffAt hρx).continuousAt.preimage_mem_nhds (by rwa [hψx]))
  have hsub : ball (ρ x) ε ∩ ψ ⁻¹' t ⊆ ρ '' (S ∩ N ∩ t) := fun s hs ↦
    ⟨ψ s, ⟨⟨(hψ.apply_mem hs.1).1, hON (hψ.apply_mem hs.1).2⟩, hs.2⟩, hψ.leftInvOn hs.1⟩
  refine pos_iff_ne_zero.2 fun h0 ↦ (measure_pos_of_mem_nhds volume hG).ne' ?_
  rw [euclideanHausdorffMeasure_eq_zero_iff] at h0
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, euclideanHausdorffMeasure_eq_zero_iff]
  refine measure_mono_null hsub (nonpos_iff_eq_zero.1 ?_)
  refine ((hC.mono inter_subset_right).hausdorffMeasure_image_le k.cast_nonneg).trans_eq ?_
  rw [measure_mono_null inter_subset_left h0, mul_zero]

/-- A set that is a `k`-dimensional embedded submanifold near each of its points is countably
`k`-rectifiable. -/
theorem countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt [SecondCountableTopology E]
    (hr : r ≠ 0) (h : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) :
    CountablyRectifiable k S := by
  obtain ⟨I, ψ, ρ, O, ε, -, hI, hS, -, hψ⟩ := exists_countable_cover_isLocalParametrization h
  have := hI.to_subtype
  rw [← IsLocalParametrization.iUnion_image_eq (fun x : I ↦ hψ x x.property) (by simpa using hS)]
  exact .iUnion fun x ↦ .of_hasFDerivWithinAt fun t ht ↦
    (((hψ x x.property).contDiffAt ht).differentiableAt hr).hasFDerivAt.hasFDerivWithinAt

end TauCeti
