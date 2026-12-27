/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Geometry.Manifold.ContMDiff.Chart.Cutoff
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Topology.Algebra.Support

/-!
# Smooth approximation in a single chart

A compactly supported `C¹` function supported in a chart admits smooth approximations with
uniform convergence of its values and chart derivatives. The supports lie in a common compact
subset of a prescribed open neighbourhood of the original support. The proof mollifies in
coordinates and transplants the approximations back to the manifold.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N]

variable [IsManifold J ∞ N] [T2Space N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Smooth approximation in one chart.** A compactly supported `C¹` function supported in
the source of the preferred chart at `p` is the uniform limit of smooth functions whose chart
derivatives converge uniformly. Their supports lie in a common compact subset of the prescribed
open neighbourhood `O`. -/
theorem exists_contMDiff_tendstoUniformly_of_tsupport_subset_chart (p : N)
    {ζ : N → V} (hζ : ContMDiff J 𝓘(ℝ, V) 1 ζ) (hc : HasCompactSupport ζ) {O : Set N}
    (hO : IsOpen O) (hζs : tsupport ζ ⊆ (chartAt G p).source) (hζO : tsupport ζ ⊆ O) :
    ∃ (hs : ℕ → N → V) (K : Set N), IsCompact K ∧ K ⊆ O ∧
      (∀ n, ContMDiff J 𝓘(ℝ, V) ∞ (hs n) ∧ tsupport (hs n) ⊆ K) ∧
      TendstoUniformly hs ζ atTop ∧
      TendstoUniformlyOn
        (fun n y ↦ fderiv ℝ (hs n ∘ (extChartAt J p).symm) (extChartAt J p y))
        (fun y ↦ fderiv ℝ (ζ ∘ (extChartAt J p).symm) (extChartAt J p y)) atTop
        (chartAt G p).source := by
  set φ := extChartAt J p with hφ
  have hsrc : φ.source = (chartAt G p).source := extChartAt_source J p
  have hKs : tsupport ζ ⊆ φ.source := hsrc ▸ hζs
  set U := φ.target ∩ φ.symm ⁻¹' O
  have hU : IsOpen U := isOpen_extChartAt_target_inter_preimage (I := J) hO p
  let g := φ.target.indicator (ζ ∘ φ.symm)
  have hgU : tsupport g ⊆ U := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := tsupport_indicator_comp_extChartAt_symm_subset (J := J) p hc hζs hz
    exact ⟨φ.map_source (hKs hy), by rw [mem_preimage, φ.left_inv (hKs hy)]; exact hζO hy⟩
  obtain ⟨gs, Kg, hKg, hKgU, hgs, hval, hder⟩ :=
    ContDiff.exists_contDiff_hasCompactSupport_tendstoUniformly_fderiv
      (contDiff_indicator_comp_extChartAt_symm (J := J) p hζ hc hζs)
      (HasCompactSupport.of_tsupport_subset_image hc
        ((continuousOn_extChartAt p).mono hKs)
        (tsupport_indicator_comp_extChartAt_symm_subset (J := J) p hc hζs)) hU hgU
  have hKgt : Kg ⊆ φ.target := fun z hz ↦ (hKgU hz).1
  have hK : IsCompact (φ.symm '' Kg) :=
    hKg.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKgt)
  choose hs hsm _hc hsupp heq using fun n ↦
    exists_contMDiff_comp_extChartAt_symm_eq (I := J) (c := p) (hgs n).1
      (hKg.of_isClosed_subset (isClosed_tsupport _) (hgs n).2) ((hgs n).2.trans hKgt)
  have hsK (n : ℕ) : tsupport (hs n) ⊆ φ.symm '' Kg := (hsupp n).trans (image_mono (hgs n).2)
  refine ⟨hs, φ.symm '' Kg, hK, image_subset_iff.2 fun z hz ↦ (hKgU hz).2,
    fun n ↦ ⟨hsm n, hsK n⟩, ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hval ε hε] with n hn y
    by_cases hys : y ∈ φ.source
    · have hζy : ζ y = g (φ y) := by
        simp only [g, indicator_of_mem (φ.map_source hys), comp_apply,
          φ.left_inv hys]
      have hsv : hs n y = gs n (φ y) := by
        simpa only [← hφ, φ.left_inv hys] using heq n (φ y) (φ.map_source hys)
      rw [hsv, hζy]
      exact hn (φ y)
    · have hζy : ζ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hys (hKs h)
      have hsy : hs n y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
        obtain ⟨z, hz, rfl⟩ := hsK n h
        exact hys (φ.map_target (hKgt hz))
      simpa only [hsy, hζy, dist_self] using hε
  · refine ((hder.comp φ).tendstoUniformlyOn.congr (.of_forall fun n y hy ↦ ?_)).congr_right
      fun y hy ↦ ?_
    · have hcomp : hs n ∘ φ.symm =ᶠ[𝓝 (φ y)] gs n := eventually_of_mem
        ((isOpen_extChartAt_target p).mem_nhds (φ.map_source (hsrc ▸ hy))) (heq n)
      exact hcomp.fderiv_eq.symm
    · exact (eqOn_indicator.eventuallyEq_of_mem
        ((isOpen_extChartAt_target p).mem_nhds (φ.map_source (hsrc ▸ hy)))).fderiv_eq

end TauCeti.Manifold
