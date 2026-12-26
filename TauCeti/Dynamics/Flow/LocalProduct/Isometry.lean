/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LocalProduct

/-!
# Hyperbolic local product structure of isometric flows

When every time map of a flow is an isometry, the local strong stable and unstable sets are single
points, so hyperbolic local product structure says that the points near `x` are exactly the points
`g v x` for small `v`, each for a unique small `v`
(`TauCeti.hasFlowHyperbolicLocalProductStructure_iff_of_isometry`). The translation flow of a circle
and linear flows on a torus are checked against this criterion in
`TauCeti.Examples.Dynamics.Flow.LocalProduct`.
-/

public section

open Filter Set
open scoped Topology

namespace Flow

variable {X : Type*} [MetricSpace X] {g : Flow ℝ X}

/-- For a flow by isometries the local strong stable sets are single points. -/
theorem localStrongStableSet_eq_singleton_of_isometry (hg : ∀ t, Isometry (g t)) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : X) : g.localStrongStableSet x δ = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 (mem_localStrongStableSet_self hδ))
  have h := (mem_localStrongStableSet_iff.1 hy).2
  simp only [(hg _).dist_eq] at h
  exact (dist_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h)).symm

/-- For a flow by isometries the local strong unstable sets are single points. -/
theorem localStrongUnstableSet_eq_singleton_of_isometry (hg : ∀ t, Isometry (g t)) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : X) : g.localStrongUnstableSet x δ = {x} := by
  rw [← localStrongStableSet_reverse]
  exact localStrongStableSet_eq_singleton_of_isometry
    (fun t ↦ by rw [coe_reverse_apply]; exact hg (-t)) hδ x

end Flow

namespace TauCeti

variable {X : Type*} [MetricSpace X] {g : Flow ℝ X}

/-- A flow by isometries has hyperbolic local product structure exactly when it has no fixed point
and, at every small scale `δ`, every point `z` near `x` is `g v x` for a unique `v ∈ [-δ, δ]`. -/
theorem hasFlowHyperbolicLocalProductStructure_iff_of_isometry (hg : ∀ t, Isometry (g t)) :
    HasFlowHyperbolicLocalProductStructure g ↔ (∀ x, ∃ t : ℝ, g t x ≠ x) ∧
      ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ), ∀ ⦃x z : X⦄, dist x z < e →
        ∃! v : ℝ, v ∈ Icc (-δ) δ ∧ g v x = z := by
  have hiff {δ : ℝ} (hδ : 0 ≤ δ) (x z : X) (v : ℝ) : (g.localStrongStableSet (g v x) δ ∩
      g.localStrongUnstableSet z δ).Nonempty ↔ g v x = z := by
    rw [Flow.localStrongStableSet_eq_singleton_of_isometry hg hδ,
      Flow.localStrongUnstableSet_eq_singleton_of_isometry hg hδ, singleton_inter_nonempty,
      mem_singleton_iff]
  constructor
  · refine fun h ↦ ⟨h.no_fixed_point, ?_⟩
    obtain ⟨δ₀, hδ₀, hglue⟩ := h.gluing
    refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
    simpa only [hiff hδ.1.le] using hglue δ hδ
  · rintro ⟨hfix, δ₀, hδ₀, hglue⟩
    refine ⟨hfix, ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩,
      1, one_pos, 1, one_pos, 1, le_rfl, fun x y hy t _ ↦ ?_, fun x y hy t _ ↦ ?_⟩
    · simpa only [hiff hδ.1.le] using hglue δ hδ
    · rw [Flow.localStrongStableSet_eq_singleton_of_isometry hg zero_le_one,
        mem_singleton_iff] at hy
      simp [hy]
    · rw [Flow.localStrongUnstableSet_eq_singleton_of_isometry hg zero_le_one,
        mem_singleton_iff] at hy
      simp [hy]

end TauCeti
