/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Expansive.Flow
public import TauCeti.Dynamics.Flow.DynamicalDistance
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import TauCeti.Dynamics.TopologicalEntropy.Basic
import Mathlib.Dynamics.TopologicalEntropy.Subset

/-!
# Two-sided Bowen balls of expansive flows

For a Bowen–Walters expansive flow `g`, the points whose orbit stays close to that of `x` at all
real times lie on a short orbit segment through `x`
(`TauCeti.IsExpansiveFlow.exists_twoSidedBowenBall_subset`). On a compact space every time-`t` map
has topological entropy `0` on such a segment, hence on the two-sided Bowen balls of small radius.

The file also contains the stability of expansiveness under time reversal and constant time
changes, and the theorem that the fixed points of an expansive flow are isolated points of the
space.

## Main results

* `TauCeti.IsExpansiveFlow.exists_twoSidedBowenBall_subset`: for every `η > 0` there is `ε > 0`
  with `g.twoSidedBowenBall x ε ⊆ g^[-η, η] x` for every `x`.
* `TauCeti.IsExpansiveFlow.exists_coverEntropy_twoSidedBowenBall_eq_zero`: every time-`t` map has
  entropy `0` on the two-sided Bowen balls of small radius.
* `TauCeti.IsExpansiveFlow.isOpen_singleton`: fixed points are isolated.
* `TauCeti.isExpansiveFlow_reverse_iff`, `TauCeti.isExpansiveFlow_timeChange_iff`: invariance under
  time reversal and constant time changes.
* `TauCeti.not_isExpansiveFlow_of_isometry`: a flow by isometries is not expansive when points off
  the orbit of `x` accumulate at `x`.
-/

public section

open Dynamics Filter Set Topology
open scoped Uniformity

namespace TauCeti

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}

/-- **Two-sided Bowen balls of an expansive flow are short orbit segments.** For every `η > 0`
there is `ε > 0` such that every point whose orbit stays within `ε` of that of `x` at all times is
`g u x` for some `|u| ≤ η`. -/
theorem IsExpansiveFlow.exists_twoSidedBowenBall_subset (h : IsExpansiveFlow g) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε > 0, ∀ x, g.twoSidedBowenBall x ε ⊆ (fun u ↦ g u x) '' Icc (-η) η := by
  obtain ⟨δ, hδ, hsep⟩ := isExpansiveFlow_iff.1 h η hη
  refine ⟨δ / 2, half_pos hδ, fun x y hy ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := hsep x y id continuous_id rfl fun t ↦
    (g.mem_twoSidedBowenBall_iff.1 hy t).trans_lt (half_lt_self hδ)
  exact ⟨u, abs_le.1 hu.le, rfl⟩

/-- Expansiveness passes to a constant nonzero time change. -/
theorem IsExpansiveFlow.timeChange (h : IsExpansiveFlow g) {a : ℝ} (ha : a ≠ 0) :
    IsExpansiveFlow (g.timeChange a) := by
  refine isExpansiveFlow_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hsep⟩ := isExpansiveFlow_iff.1 h (|a| * ε) (mul_pos (abs_pos.2 ha) hε)
  refine ⟨δ, hδ, fun x y s hs hs₀ hxy ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := hsep x y (fun t ↦ a * s (t / a))
    (continuous_const.mul (hs.comp (continuous_id.div_const a))) (by simp [hs₀]) fun t ↦ by
      simpa [mul_div_cancel₀ _ ha] using hxy (t / a)
  refine ⟨u / a, ?_, by simp [mul_div_cancel₀ _ ha]⟩
  rwa [abs_div, div_lt_iff₀' (abs_pos.2 ha)]

/-- A flow is expansive iff its time change by a nonzero constant is. -/
theorem isExpansiveFlow_timeChange_iff {a : ℝ} (ha : a ≠ 0) :
    IsExpansiveFlow (g.timeChange a) ↔ IsExpansiveFlow g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.timeChange ha⟩
  have h' := h.timeChange (inv_ne_zero ha)
  have : (g.timeChange a).timeChange a⁻¹ = g := by
    ext t x
    simp [mul_inv_cancel_left₀ ha]
  rwa [this] at h'

/-- A flow is expansive iff its time reversal is. -/
theorem isExpansiveFlow_reverse_iff : IsExpansiveFlow g.reverse ↔ IsExpansiveFlow g := by
  have : g.reverse = g.timeChange (-1) := by
    ext t x
    simp
  rw [this, isExpansiveFlow_timeChange_iff (by simp)]

/-- A flow by isometries is not expansive if points off the orbit of `x` accumulate at `x`. For
instance a linear flow on the torus of dimension at least two is not expansive. -/
theorem not_isExpansiveFlow_of_isometry (hg : ∀ s, Isometry (g s)) {x : X}
    (hx : ∃ᶠ y in 𝓝 x, y ∉ range fun u ↦ g u x) : ¬ IsExpansiveFlow g := by
  intro h
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  obtain ⟨y, hy, hyε⟩ := (hx.and_eventually (Metric.closedBall_mem_nhds x hε)).exists
  refine hy (image_subset_range _ _ (hsub x ?_))
  rwa [g.twoSidedBowenBall_of_isometry hg]

/-- On a compact space the time-`t` maps have topological entropy `0` on every orbit segment
`g^[a, b] x` with `a ≤ b`. -/
theorem coverEntropy_flow_image_Icc_eq_zero [CompactSpace X] (g : Flow ℝ X) (t : ℝ) (x : X)
    {a b : ℝ} (hab : a ≤ b) : coverEntropy (g t) ((fun u ↦ g u x) '' Icc a b) = 0 := by
  classical
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_)
    (coverEntropy_nonneg _ ((nonempty_Icc.2 hab).image _))
  -- the flow moves all points by little in a short time
  have hcont : UniformContinuousOn (fun p : ℝ × X ↦ g p.1 p.2) (Icc a b ×ˢ univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous g.cont'.continuousOn
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 hcont ε hε
  obtain ⟨J, hJ, hJfin, hcov⟩ := (isCompact_Icc (a := a) (b := b)).finite_cover_balls hδ
  refine coverEntropyEntourage_nonpos_of_coverMincard_le (b := (hJfin.toFinset.image
    fun u ↦ g u x).card) fun n ↦ IsDynCoverOf.coverMincard_le_card ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, huv⟩ := mem_iUnion₂.1 (hcov hu)
  refine ⟨g v x, by simpa using ⟨v, hv, rfl⟩, mem_dynEntourage.2 fun k _ ↦ hεU ?_⟩
  have key (w : ℝ) : (g t)^[k] (g w x) = g w (g (k * t) x) := by
    rw [← g.map_nsmul, nsmul_eq_mul, ← g.map_add, ← g.map_add, add_comm]
  rw [key, key]
  exact hδε (u, _) ⟨hu, mem_univ _⟩ (v, _) ⟨hJ hv, mem_univ _⟩
    (by simpa [Prod.dist_eq, hδ] using huv)

/-- **An expansive flow has no entropy on two-sided Bowen balls of small radius.** For an expansive
flow on a compact space there is `ε > 0` such that every time-`t` map has topological entropy `0`
on every set `g.twoSidedBowenBall x ε`. -/
theorem IsExpansiveFlow.exists_coverEntropy_twoSidedBowenBall_eq_zero [CompactSpace X]
    (h : IsExpansiveFlow g) :
    ∃ ε > 0, ∀ t x, coverEntropy (g t) (g.twoSidedBowenBall x ε) = 0 := by
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  refine ⟨ε, hε, fun t x ↦ le_antisymm ?_
    (coverEntropy_nonneg _ ⟨x, g.mem_twoSidedBowenBall_self hε.le x⟩)⟩
  exact (coverEntropy_monotone _ (hsub x)).trans
    (coverEntropy_flow_image_Icc_eq_zero g t x (by norm_num)).le

end Pseudo

/-- **Fixed points of an expansive flow are isolated** in the ambient space (Bowen–Walters): the
constant reparametrization `0` compares the orbit of a nearby point with a fixed point. -/
theorem IsExpansiveFlow.isOpen_singleton {X : Type*} [MetricSpace X] {g : Flow ℝ X}
    (h : IsExpansiveFlow g) {x : X} (hx : ∀ t, g t x = x) : IsOpen {x} := by
  obtain ⟨δ, hδ, hsep⟩ := isExpansiveFlow_iff.1 h 1 one_pos
  refine Metric.isOpen_singleton_iff.2 ⟨δ, hδ, fun y hy ↦ ?_⟩
  obtain ⟨u, -, rfl⟩ := hsep x y (fun _ ↦ 0) continuous_const rfl fun t ↦ by
    simpa [hx, dist_comm] using hy
  exact hx u

end TauCeti
