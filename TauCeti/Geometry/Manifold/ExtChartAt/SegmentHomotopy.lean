/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Homotopies along segments in a chart

Two maps into a manifold that are close to each other in an extended chart are homotopic along the
segments of the chart joining their values
(`TauCeti.exists_homotopy_forall_apply_eq_extChartAt_symm`).

To control which points this homotopy meets, let `V` be a map into the domain `U` of a
parametrization `g`, such as the inverse of a chart, and suppose that `g ∘ V` maps a compact set
`K'` to the complement of a closed set `Z`. Then all points close to `V z` are in `U`, and for
`z ∈ K'` the map `g` sends them to one compact set disjoint from `Z`
(`TauCeti.exists_pos_exists_isCompact_forall_dist_le`).
-/

public section

open Metric Set Topology
open scoped Manifold

namespace TauCeti

/-- Let `V` map the compact set `K` into the domain `U` of `g`, and let `g ∘ V` map the compact
subset `K'` to the complement of a closed set `Z`. Then the points within some `δ > 0` of `V z`, for
`z ∈ K`, are in `U`, and for `z ∈ K'` the map `g` sends them to a compact set disjoint from `Z`. -/
theorem exists_pos_exists_isCompact_forall_dist_le {X E M : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] [LocallyCompactSpace E] [TopologicalSpace M] {V : X → E} {K K' : Set X}
    (hK : IsCompact K) (hK' : IsCompact K') (hK'K : K' ⊆ K) (hV : ContinuousOn V K) {U : Set E}
    (hU : IsOpen U) (hVU : MapsTo V K U) {g : E → M} (hg : ContinuousOn g U) {Z : Set M}
    (hZ : IsClosed Z) (hVZ : ∀ z ∈ K', g (V z) ∉ Z) :
    ∃ δ > 0, ∃ C, IsCompact C ∧ Disjoint C Z ∧
      ∀ z ∈ K, ∀ x, dist x (V z) ≤ δ → x ∈ U ∧ (z ∈ K' → g x ∈ C) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := (hK.image_of_continuousOn hV).exists_cthickening_subset_open hU
    (image_subset_iff.2 hVU)
  have hS : IsCompact (V '' K') := hK'.image_of_continuousOn (hV.mono hK'K)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hS.exists_cthickening_subset_open
    (hg.isOpen_inter_preimage hU hZ.isOpen_compl)
    (image_subset_iff.2 fun z hz ↦ ⟨hVU (hK'K hz), hVZ z hz⟩)
  obtain ⟨δ₃, hδ₃, h₃⟩ := hS.exists_isCompact_cthickening
  have h₂' := (cthickening_mono (min_le_left δ₂ δ₃) (V '' K')).trans h₂
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, g '' cthickening (min δ₂ δ₃) (V '' K'),
    (h₃.of_isClosed_subset isClosed_cthickening
      (cthickening_mono (min_le_right _ _) _)).image_of_continuousOn
        (hg.mono (h₂'.trans inter_subset_left)),
    disjoint_left.2 (forall_mem_image.2 fun x hx ↦ (h₂' hx).2), fun z hz x hx ↦
      ⟨h₁ (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem V hz)
        (hx.trans (min_le_left _ _))), fun hzK' ↦ mem_image_of_mem g
          (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem V hzK')
            (hx.trans (min_le_right _ _)))⟩⟩

/-- **The homotopy along segments in a chart.** Let `σ` and `τ` be the maps into a manifold given in
the extended chart at `y` by `V` and `u`, and suppose that the segments from `V z` to `u z` are in
the chart target. Then `(t, z) ↦ φ⁻¹ (V z + t (u z - V z))` is a homotopy from `σ` to `τ`. -/
theorem exists_homotopy_forall_apply_eq_extChartAt_symm {X E H M : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {y : M} {V u : X → E} (hV : Continuous V)
    (hu : Continuous u)
    (hseg : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, V z + t • (u z - V z) ∈ (extChartAt I y).target)
    {σ τ : C(X, M)} (hσ : ∀ z, σ z = (extChartAt I y).symm (V z))
    (hτ : ∀ z, τ z = (extChartAt I y).symm (u z)) :
    ∃ F : σ.Homotopy τ, ∀ p : unitInterval × X,
      F p = (extChartAt I y).symm (V p.2 + (p.1 : ℝ) • (u p.2 - V p.2)) :=
  ⟨{ toFun := fun p ↦ (extChartAt I y).symm (V p.2 + (p.1 : ℝ) • (u p.2 - V p.2))
     continuous_toFun := (continuousOn_extChartAt_symm y).comp_continuous (by fun_prop)
      fun p ↦ hseg p.2 p.1 p.1.property
     map_zero_left := fun z ↦ by simp [hσ]
     map_one_left := fun z ↦ by simp [hτ] }, fun _ ↦ rfl⟩

end TauCeti
