/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj
import Mathlib.Analysis.Convex.Topology

/-!
# A common interior fixed point

Metric projection selects an interior point fixed by all linear isometries of a convex set.
-/

public section

noncomputable section

open Set TauCeti

variable {V : Type*} [NormedAddCommGroup V] {C : Set V}
variable [InnerProductSpace ℝ V]

/-- Every convex set with nonempty interior in a real Hilbert space has an interior point
fixed by all linear isometries preserving the set. Choose the center of least norm among
balls of the same positive radius contained in its closure. -/
theorem Convex.exists_mem_interior_fixed_of_isometry [CompleteSpace V]
    (h : Convex ℝ C) (hn : (interior C).Nonempty) :
    ∃ e ∈ interior C, ∀ g : V ≃ₗ[ℝ] V, g '' C = C → Isometry g → g e = e := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let S := ⋂ z ∈ Metric.ball (0 : V) r, (fun y ↦ y + z) ⁻¹' closure C
  have hs (y : V) : y ∈ S ↔ Metric.ball y r ⊆ closure C := by
    simp only [S, mem_iInter, mem_preimage]
    constructor
    · intro hy z hz
      simpa using hy (z - y) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    · intro hy z hz
      apply hy
      simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hne : S.Nonempty := ⟨x, (hs x).mpr (hb.trans subset_closure)⟩
  have hcl : IsClosed S :=
    isClosed_biInter fun _ _ ↦ isClosed_closure.preimage (continuous_id.add continuous_const)
  have hv : Convex ℝ S :=
    convex_iInter fun z ↦ convex_iInter fun _ ↦ h.closure.translate_preimage_left z
  have he := (hs _).mp (metricProj_mem hne hcl.isComplete hv 0)
  refine ⟨metricProj S 0, (h.interior_closure_eq_interior_of_nonempty_interior ⟨x, hx⟩).subset
    (mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, he⟩)), fun g hg hi ↦ ?_⟩
  refine eq_metricProj_of_norm_sub_eq_infDist hcl.isComplete hv ((hs _).mpr ?_) ?_
  · intro y hy
    obtain ⟨z, rfl⟩ := g.surjective y
    rw [Metric.mem_ball, hi.dist_eq] at hy
    exact hg ▸ image_closure_subset_closure_image hi.continuous (mem_image_of_mem g (he hy))
  · rw [zero_sub, norm_neg, hi.norm_map_of_map_zero (map_zero g)]
    simpa only [zero_sub, norm_neg] using norm_sub_metricProj hne hcl.isComplete hv 0
