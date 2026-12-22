/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Smooth approximation in a single chart

A compactly supported `C¹` function supported in a chart admits smooth approximations with
uniform convergence of its values and chart derivatives. The supports lie in a common compact
subset of a prescribed open set in the chart source. The proof mollifies in coordinates and
transplants the approximations back to the manifold.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N]

/-- A function on `N`, read in the extended chart at `p` and extended by zero off its target. -/
private def chartTransfer (p : N) (ζ : N → ℝ) : F → ℝ :=
  (extChartAt J p).target.indicator (ζ ∘ (extChartAt J p).symm)

private theorem chartTransfer_eventuallyEq (p : N) (ζ : N → ℝ) {z : F}
    (hz : z ∈ (extChartAt J p).target) :
    chartTransfer (J := J) p ζ =ᶠ[𝓝 z] ζ ∘ (extChartAt J p).symm :=
  eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hz) fun _ hw ↦ indicator_of_mem hw _

omit [J.Boundaryless] in
private theorem tsupport_chartTransfer_subset (p : N) {ζ : N → ℝ} (hc : HasCompactSupport ζ)
    (hζ : tsupport ζ ⊆ (chartAt G p).source) :
    tsupport (chartTransfer (J := J) p ζ) ⊆ extChartAt J p '' tsupport ζ := by
  have hKs : tsupport ζ ⊆ (extChartAt J p).source := by rwa [extChartAt_source]
  refine closure_minimal (fun z hz ↦ ?_)
    (hc.image_of_continuousOn ((continuousOn_extChartAt p).mono hKs)).isClosed
  by_cases hzt : z ∈ (extChartAt J p).target
  · rw [mem_support, chartTransfer, indicator_of_mem hzt] at hz
    exact ⟨(extChartAt J p).symm z, subset_tsupport _ hz, (extChartAt J p).right_inv hzt⟩
  · exact absurd (indicator_of_notMem hzt _) hz

variable [IsManifold J ∞ N] [T2Space N]

omit [T2Space N] in
private theorem contDiff_chartTransfer (p : N) {ζ : N → ℝ} (hζ : ContMDiff J 𝓘(ℝ) 1 ζ)
    (hc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ (chartAt G p).source) :
    ContDiff ℝ 1 (chartTransfer (J := J) p ζ) := by
  have htarget := isOpen_extChartAt_target (I := J) p
  refine ContDiffOn.contDiff_of_tsupport_subset ?_ htarget
    ((tsupport_chartTransfer_subset p hc hζs).trans (image_subset_iff.2 fun y hy ↦
      (extChartAt J p).map_source ((extChartAt_source J p).symm ▸ hζs hy)))
  intro z hz
  exact (((hζ _).contDiffAt_comp_extChartAt_symm_of_mem_target hz).congr_of_eventuallyEq
    (chartTransfer_eventuallyEq p ζ hz)).contDiffWithinAt

variable [FiniteDimensional ℝ F]

/-- **Smooth approximation in one chart.** A compactly supported `C¹` function supported in an
open subset `O` of the source of the preferred chart at `p` is the uniform limit of smooth
functions supported in one compact subset of `O`, whose chart derivatives converge uniformly. -/
theorem exists_contMDiff_tendstoUniformly_of_tsupport_subset_chart (p : N)
    {ζ : N → ℝ} (hζ : ContMDiff J 𝓘(ℝ) 1 ζ) (hc : HasCompactSupport ζ) {O : Set N}
    (hO : IsOpen O) (hOs : O ⊆ (chartAt G p).source) (hζO : tsupport ζ ⊆ O) :
    ∃ (hs : ℕ → N → ℝ) (K : Set N), IsCompact K ∧ K ⊆ O ∧
      (∀ n, ContMDiff J 𝓘(ℝ) ∞ (hs n) ∧ tsupport (hs n) ⊆ K) ∧
      TendstoUniformly hs ζ atTop ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ (chartAt G p).source,
        ‖fderiv ℝ (hs n ∘ (extChartAt J p).symm) (extChartAt J p y) -
          fderiv ℝ (ζ ∘ (extChartAt J p).symm) (extChartAt J p y)‖ ≤ ε := by
  set φ := extChartAt J p with hφ
  have hsrc : φ.source = (chartAt G p).source := extChartAt_source J p
  have hKs : tsupport ζ ⊆ φ.source := hsrc ▸ hζO.trans hOs
  set U := φ.target ∩ φ.symm ⁻¹' O
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hO
  have hgU : tsupport (chartTransfer (J := J) p ζ) ⊆ U := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := tsupport_chartTransfer_subset p hc (hζO.trans hOs) hz
    exact ⟨φ.map_source (hKs hy), by rw [mem_preimage, φ.left_inv (hKs hy)]; exact hζO hy⟩
  obtain ⟨gs, Kg, hKg, hKgU, hgs, hval, hder⟩ :=
    ContDiff.exists_contDiff_hasCompactSupport_tendstoUniformly_fderiv
      (contDiff_chartTransfer p hζ hc (hζO.trans hOs))
      ((hc.image_of_continuousOn ((continuousOn_extChartAt p).mono hKs)).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_chartTransfer_subset p hc (hζO.trans hOs))) hU hgU
  have hKgt : Kg ⊆ φ.target := fun z hz ↦ (hKgU hz).1
  have hK : IsCompact (φ.symm '' Kg) :=
    hKg.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKgt)
  choose hs hsm _hc hsupp heq using fun n ↦
    exists_contMDiff_comp_extChartAt_symm_eq (I := J) (c := p) (hgs n).1
      (hKg.of_isClosed_subset (isClosed_tsupport _) (hgs n).2) ((hgs n).2.trans hKgt)
  have hsK (n : ℕ) : tsupport (hs n) ⊆ φ.symm '' Kg := (hsupp n).trans (image_mono (hgs n).2)
  refine ⟨hs, φ.symm '' Kg, hK, image_subset_iff.2 fun z hz ↦ (hKgU hz).2,
    fun n ↦ ⟨hsm n, hsK n⟩, ?_, fun ε hε ↦ ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hval ε hε] with n hn y
    by_cases hys : y ∈ φ.source
    · have hζy : ζ y = chartTransfer (J := J) p ζ (φ y) := by
        simp only [chartTransfer, ← hφ, indicator_of_mem (φ.map_source hys), comp_apply,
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
  · filter_upwards [Metric.tendstoUniformly_iff.1 hder ε hε] with n hn y hy
    have hz : φ y ∈ φ.target := φ.map_source (hsrc ▸ hy)
    have hcomp : hs n ∘ φ.symm =ᶠ[𝓝 (φ y)] gs n :=
      eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hz) (heq n)
    rw [hcomp.fderiv_eq,
      ← (chartTransfer_eventuallyEq p ζ hz).fderiv_eq, ← dist_eq_norm, dist_comm]
    exact (hn _).le

end TauCeti.Manifold
