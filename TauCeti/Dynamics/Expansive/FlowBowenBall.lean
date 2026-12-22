/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Expansive.Flow
public import TauCeti.Dynamics.Flow.DynamicalDistance
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import TauCeti.Dynamics.Entropy.FlowOrbitSegment
import Mathlib.Dynamics.TopologicalEntropy.Subset

/-!
# Two-sided Bowen balls of expansive flows

For a Bowen–Walters expansive flow `g`, the points whose orbit stays close to that of `x` at all
real times lie on a short orbit segment through `x`
(`TauCeti.IsExpansiveFlow.exists_twoSidedBowenBall_subset`). On a compact space every time-`t` map
has topological entropy `0` on such a segment (`Flow.coverEntropy_image_eq_zero`), hence on the
two-sided Bowen balls of small radius.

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
  rw [g.reverse_eq_timeChange_neg_one, isExpansiveFlow_timeChange_iff (by simp)]

/-- A flow by isometries is not expansive if points off the orbit of `x` accumulate at `x`. For
instance a linear flow on the torus of dimension at least two is not expansive. -/
theorem not_isExpansiveFlow_of_isometry (hg : ∀ s, Isometry (g s)) {x : X}
    (hx : ∃ᶠ y in 𝓝 x, y ∉ range fun u ↦ g u x) : ¬ IsExpansiveFlow g := by
  intro h
  obtain ⟨ε, hε, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  obtain ⟨y, hy, hyε⟩ := (hx.and_eventually (Metric.closedBall_mem_nhds x hε)).exists
  refine hy (image_subset_range _ _ (hsub x ?_))
  rwa [g.twoSidedBowenBall_of_isometry hg]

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
    (g.coverEntropy_image_eq_zero isCompact_Icc (nonempty_Icc.2 (by norm_num)) x t).le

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
