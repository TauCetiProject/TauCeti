/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Analysis.InnerProductSpace.EuclideanDist

/-!
# Neighbourhood bases read in an extended chart

A neighbourhood basis of the chart point of `x` in the model vector space pulls back to a
neighbourhood basis of `x` inside the chart source (`Filter.HasBasis.nhds_extChartAt`). The model
may have boundary. In particular every neighbourhood of `x` in a finite-dimensional real manifold
contains an open Euclidean ball around `x` in the chart at `x`
(`TauCeti.exists_isOpen_mem_iff_norm_toEuclidean_extChartAt_lt`).
-/

public section

open Set Topology

variable {𝕜 E H M ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Neighbourhood bases in a chart.** If the sets `s i` form a neighbourhood basis of the chart
point of `x`, then the points of the chart source at `x` with coordinates in `s i` form a
neighbourhood basis of `x`. When `s i` is open, so is this set, by `isOpen_extChartAt_preimage'`. -/
theorem Filter.HasBasis.nhds_extChartAt {x : M} {P : ι → Prop} {s : ι → Set E}
    (h : (𝓝 (extChartAt I x x)).HasBasis P s) :
    (𝓝 x).HasBasis P fun i ↦ (extChartAt I x).source ∩ extChartAt I x ⁻¹' s i := by
  refine ⟨fun G ↦ ⟨fun hG ↦ ?_, fun ⟨i, hi, hiG⟩ ↦ Filter.mem_of_superset (Filter.inter_mem
    (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds (h.mem_of_mem hi))) hiG⟩⟩
  obtain ⟨i, hi, hiG⟩ := h.mem_iff.1 ((continuousAt_extChartAt_symm x).preimage_mem_nhds
    ((extChartAt_to_inv (I := I) x).symm ▸ hG))
  exact ⟨i, hi, fun y hy ↦ (extChartAt I x).left_inv hy.1 ▸ hiG hy.2⟩

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Euclidean balls in a chart.** Every neighbourhood of `x` contains an open Euclidean ball `U`
of positive radius around `x` in the chart at `x`. -/
theorem exists_isOpen_mem_iff_norm_toEuclidean_extChartAt_lt {x : M} {G : Set M} (hG : G ∈ 𝓝 x) :
    ∃ U ⊆ G, IsOpen U ∧ x ∈ U ∧ ∃ r > 0, ∀ y, y ∈ U ↔ y ∈ (extChartAt I x).source ∧
      ‖toEuclidean (extChartAt I x y) - toEuclidean (extChartAt I x x)‖ < r := by
  obtain ⟨r, hr, hrG⟩ := (Euclidean.nhds_basis_ball.nhds_extChartAt (I := I)).mem_iff.1 hG
  refine ⟨_, hrG, isOpen_extChartAt_preimage' x Euclidean.isOpen_ball,
    ⟨mem_extChartAt_source x, mem_preimage.2 (Euclidean.mem_ball_self hr)⟩, r, hr, fun y ↦ ?_⟩
  rw [mem_inter_iff, mem_preimage, Euclidean.mem_ball_iff_norm]

end TauCeti
