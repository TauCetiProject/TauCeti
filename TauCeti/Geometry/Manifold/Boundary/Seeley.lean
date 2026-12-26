/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Model
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-!
# Smooth representatives across a half-space chart

A Banach-valued function smooth up to the boundary admits a smooth representative on the
whole model vector space near each point. This gives local extensions to an ambient manifold
whenever the chart coordinates themselves extend. We use Seeley's half-space extension in
the form `TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace`, with
`TauCeti.euclideanFinConsEquiv` putting the normal coordinate first.

## References

* R. T. Seeley, *Extension of C∞ functions defined in a half space* (1964).
-/

public section

open Filter Function Set TauCeti TauCeti.HalfSpaceExtension
open scoped ContDiff Manifold Topology

/-- Near any point of a manifold with boundary, a `C^k` function in a neighbourhood of the
point agrees with a globally `C^k` function of the preferred extended chart coordinates.
This includes the case `k = ∞` and points on the boundary. -/
theorem ContMDiffOn.exists_contDiff_comp_extChartAt_eventuallyEq_halfSpace
    {n : ℕ} {k : ℕ∞} {M F : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) k M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : M → F} {U : Set M} {x : M} (hg : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g U)
    (hU : U ∈ 𝓝 x) :
    ∃ G : EuclideanSpace ℝ (Fin (n + 1)) → F, ContDiff ℝ k G ∧
      G ∘ extChartAt (𝓡∂ (n + 1)) x =ᶠ[𝓝 x] g := by
  let I := 𝓡∂ (n + 1)
  let e := extChartAt I x
  let L := euclideanFinConsEquiv (rfl : n = n)
  -- The chart target need only be a relative neighbourhood in the half-space.
  have ht : e.target ∩ e.symm ⁻¹' U ∈ 𝓝[range I] e x :=
    inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds hU))
  obtain ⟨s, hs, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  have hL : MapsTo L (L ⁻¹' s ∩ upperHalfSpace (Fin n → ℝ)) (e.target ∩ e.symm ⁻¹' U) := by
    intro y hy
    refine hsub ⟨hy.1, ?_⟩
    simp [I, range_modelWithCornersEuclideanHalfSpace, L, mem_upperHalfSpace.mp hy.2]
  have hc : ContDiffOn ℝ k (g ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mp (hg.comp
      ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) fun _ h ↦ h.2)
  obtain ⟨G, r, hr, -, hG, heq⟩ := exists_contDiff_eqOn_upperHalfSpace
    (hc.comp L.contDiff.contDiffOn hL)
    (L.continuous.continuousAt.preimage_mem_nhds (x := L.symm (e x)) (by simpa using hs))
  refine ⟨G ∘ L.symm, hG.comp L.symm.contDiff, ?_⟩
  have hcont : ContinuousAt (L.symm ∘ e) x :=
    L.symm.continuous.continuousAt.comp (continuousAt_extChartAt x)
  filter_upwards [hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
    extChartAt_source_mem_nhds (I := I) x] with y hy hy'
  have hpos : L.symm (e y) ∈ upperHalfSpace (Fin n → ℝ) := by
    rw [mem_upperHalfSpace, euclideanFinConsEquiv_symm_apply_fst]
    have hyI := extChartAt_target_subset_range (I := I) x (e.map_source hy')
    simpa only [I, range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] using hyI
  exact (heq ⟨hy, hpos⟩).trans (congrArg g (by simp only [comp_apply,
    L.apply_symm_apply, e.left_inv hy']))
