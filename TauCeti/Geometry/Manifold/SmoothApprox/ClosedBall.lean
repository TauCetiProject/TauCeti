/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Smoothing a continuous closed ball near its boundary

Let `σ` be continuous on the closed ball `B` of radius `r` of a finite-dimensional real normed
space `E`, with values in a Hausdorff manifold `M` without boundary points, and let its boundary
sphere lie in an open set `O ⊆ M`. Then `σ` is homotopic on `B` to the restriction of a smooth map
`g : E → M` by a homotopy that keeps the boundary sphere in `O`, and `g` maps the complement of the
open ball into `O` (`ContinuousOn.exists_contMDiff_homotopy_of_mapsTo_sphere`). Disc invariants
that only see the boundary through `O`, such as framed charges measured where a section has no
zero, can therefore be computed on smooth discs.

The proof composes `σ` with the radial retraction onto `B` (`TauCeti.radialRetractionToClosedBall`),
which has compact image and is constant along the rays outside `B`. Whitney approximation with
control near the diagonal
(`ContinuousMap.exists_contMDiff_homotopyRel_of_isCompact_closure_range`), applied to the
neighbourhood `O × O ∪ Kᶜ × Kᶜ` of the diagonal for the compact image `K` of the sphere, gives a
homotopy that keeps every point sent into `K`, and in particular the rays outside `B`, in `O`.
-/

public section

open Function Metric Set Topology
open scoped ContDiff Manifold

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [BoundarylessManifold J M]
  [T2Space M]

/-- **A smooth ball homotopic to a continuous one, near its boundary.** Let `σ` be continuous on
the closed ball `B` of radius `r ≥ 0` of a finite-dimensional real normed space, with values in a
Hausdorff manifold without boundary points, and with boundary sphere in an open set `O`. There
are a `C^n` map `g`, mapping every `z` with `‖z‖ ≥ r` into `O`, and a homotopy
`Ψ : [0, 1] × B → M` from `σ` to `g` keeping the boundary sphere in `O`. -/
theorem ContinuousOn.exists_contMDiff_homotopy_of_mapsTo_sphere (n : ℕ∞) {σ : E → M} {r : ℝ}
    (hr : 0 ≤ r) (hσ : ContinuousOn σ (closedBall 0 r)) {O : Set M} (hO : IsOpen O)
    (hσO : MapsTo σ (sphere 0 r) O) :
    ∃ g : C(E, M), ContMDiff 𝓘(ℝ, E) J n g ∧ (∀ z : E, r ≤ ‖z‖ → g z ∈ O) ∧
      ∃ Ψ : C(unitInterval × closedBall (0 : E) r, M), (∀ z, Ψ (0, z) = σ z) ∧
        (∀ z, Ψ (1, z) = g z) ∧ ∀ t (z : closedBall (0 : E) r), ‖(z : E)‖ = r → Ψ (t, z) ∈ O := by
  -- The map `f = σ ∘ ρ`, constant along the rays outside the closed ball, has compact image.
  let ρ := TauCeti.radialRetractionToClosedBall (E := E) hr
  let f : C(E, M) := ⟨fun z ↦ σ (ρ z),
    hσ.comp_continuous
      (continuous_subtypeVal.comp (TauCeti.continuous_radialRetractionToClosedBall hr))
      fun z ↦ (ρ z).property⟩
  set K := σ '' sphere (0 : E) r
  have hK : IsCompact K :=
    (isCompact_sphere 0 r).image_of_continuousOn (hσ.mono sphere_subset_closedBall)
  have hKO : K ⊆ O := image_subset_iff.2 hσO
  have hfK (z : E) (hz : r ≤ ‖z‖) : f z ∈ K :=
    ⟨ρ z, mem_sphere_zero_iff_norm.2 (by
      rw [TauCeti.norm_radialRetractionToClosedBall, min_eq_right hz]), rfl⟩
  have hcl : IsCompact (closure (range f)) := by
    have hc := (isCompact_closedBall (0 : E) r).image_of_continuousOn hσ
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    rintro _ ⟨z, rfl⟩
    exact ⟨ρ z, (ρ z).property, rfl⟩
  -- Whitney approximation by a homotopy `H` staying, at the points sent to `K`, in `O`.
  set D : Set (M × M) := O ×ˢ O ∪ Kᶜ ×ˢ Kᶜ
  have hD : D ∈ 𝓝ˢ (diagonal M) := by
    refine ((hO.prod hO).union (hK.isClosed.isOpen_compl.prod
      hK.isClosed.isOpen_compl)).mem_nhdsSet.2 fun p hp ↦ ?_
    obtain ⟨y, y'⟩ := p
    obtain rfl : y = y' := hp
    by_cases hy : y ∈ K
    · exact Or.inl ⟨hKO hy, hKO hy⟩
    · exact Or.inr ⟨hy, hy⟩
  obtain ⟨g, hg, H, hH⟩ := f.exists_contMDiff_homotopyRel_of_isCompact_closure_range
    (I := 𝓘(ℝ, E)) (J := J) n hcl isClosed_empty (U := ∅) (by simp) contMDiffOn_empty hD
  have hHO (t : unitInterval) (z : E) (hz : r ≤ ‖z‖) : H (t, z) ∈ O := by
    rcases hH t z with h | h
    · exact h.1
    · exact absurd (hfK z hz) h.2
  refine ⟨g, hg, fun z hz ↦ H.apply_one z ▸ hHO 1 z hz,
    ⟨fun p ↦ H (p.1, p.2), H.continuous.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))⟩, fun z ↦ ?_, fun z ↦ H.apply_one z,
    fun t z hz ↦ hHO t z hz.ge⟩
  simp only [ContinuousMap.coe_mk, H.apply_zero, f, ρ,
    TauCeti.radialRetractionToClosedBall_of_norm_le hr (mem_closedBall_zero_iff.1 z.property)]
