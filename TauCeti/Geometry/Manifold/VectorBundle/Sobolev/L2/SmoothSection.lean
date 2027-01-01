/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric

import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Geometry.Manifold.Sobolev.L2
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.ContMDiffSection
import TauCeti.MeasureTheory.Function.LpSection.Dense
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# The `H⁰` norm of a smooth section is bounded by its `L²` norm

Let `V` be a smooth real vector bundle of finite rank over a manifold `M` modelled on `ℝⁿ`, with a
continuous fibre metric `g`, and let `μ` be a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume. The `Lᵖ` norm of a section `u`
of `V` is that of the function `x ↦ |u x|_g`, where `|·|_g` is the norm of
`TauCeti.WithFiberMetric g`.

The test localizations of a test section along a square chart partition of `V` are bounded in
`Lᵖ(ℝⁿ)` by the `Lᵖ` norm of the section
(`TauCeti.SquareChartPartition.exists_eLpNorm_testLocalization_le`). For compact `M`, a square
chart partition of the dual-density bundle of `V` defines the Sobolev spaces `H^s` of distributional
sections of `V` (`TauCeti.SquareChartPartition.sobolevSpace`), and the `H⁰` norm of a smooth section
of `V` is bounded by a constant times its `L²` norm
(`TauCeti.SquareChartPartition.exists_norm_ofContMDiffSection_zero_le_mul_eLpNorm`).

## Main results

* `TauCeti.SquareChartPartition.exists_eLpNorm_testLocalization_le`,
  `TauCeti.SquareChartPartition.exists_toReal_eLpNorm_testLocalization_le`: the test localizations
  are bounded in `Lᵖ`.
* `TauCeti.SquareChartPartition.exists_norm_ofContMDiffSection_zero_le_mul_eLpNorm`: the `H⁰` norm
  of a smooth section is bounded by its `L²` norm.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts,
  local frames and a partition of unity; `H⁰` is `L²`).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

namespace TauCeti.SquareChartPartition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  (g : ContinuousRiemannianMetric F V)

/-! ### The test localizations are bounded in `Lᵖ` -/

section TestLocalization

variable {ι : Type*} [Fintype ι] (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) F V)

/-- On the `i`-th chart source, the `i`-th test localization of a test section, read on `M`, is
bounded by a multiple of the fibre norm of the section: over the support of the `i`-th cutoff, the
frame coordinates of a vector are bounded by its fibre norm. -/
private theorem exists_norm_testLocalization_le (i : ι) (j : Fin (Module.finrank ℝ F)) :
    ∃ D : ℝ≥0, ∀ β : BundleTest 𝓘(ℝ, CoordinateSpace n) F V,
      ∀ x ∈ (A.chartData i).chart.source, ‖A.testLocalization i j β ((A.chartData i).chart x)‖ ≤
        D * ‖WithFiberMetric.toWithFiberMetric g x (β x)‖ := by
  set e := (A.chartData i).trivialization
  have := (A.chartData i).memTrivializationAtlas
  have hρe : tsupport (A.cutoff i) ⊆ (e.withFiberMetric g).baseSet := by
    rw [Trivialization.baseSet_withFiberMetric]
    exact (A.tsupport_cutoff_subset i).trans (A.chartData i).source_subset
  obtain ⟨D, hD⟩ := (e.withFiberMetric g).exists_norm_mul_norm_continuousLinearMapAt_le
    (A.cutoff i).contMDiff.continuous (A.isCompact_tsupport_cutoff i) hρe
    ((Module.finBasis ℝ F).coord j).toContinuousLinearMap
  refine ⟨D, fun β x hx ↦ ?_⟩
  have h := hD x (WithFiberMetric.toWithFiberMetric g x (β x))
  have hxe : x ∈ (e.withFiberMetric g).baseSet := by
    rw [Trivialization.baseSet_withFiberMetric]
    exact (A.chartData i).source_subset hx
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hxe,
    Trivialization.withFiberMetric_apply] at h
  rw [A.testLocalization_apply_of_mem i j β ((A.chartData i).chart.map_source hx),
    (A.chartData i).chart.left_inv hx, Complex.norm_real, norm_mul]
  simpa [Module.Basis.coord_apply] using h

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)

include hμ in
/-- **Test localizations are bounded in `Lᵖ`.** For each chart `i` and frame index `j` there is a
constant `C` such that, for every test section `β`, the `Lᵖ` norm of its test localization
`A.testLocalization i j β` for Lebesgue measure is at most `C` times the `Lᵖ(μ)` norm of `β`. -/
theorem exists_eLpNorm_testLocalization_le (p : ℝ≥0∞) (i : ι) (j : Fin (Module.finrank ℝ F)) :
    ∃ C : ℝ≥0, ∀ β : BundleTest 𝓘(ℝ, CoordinateSpace n) F V,
      eLpNorm (A.testLocalization i j β) p volume ≤
        C * eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric g x (β x)‖) p μ := by
  set c := (A.chartData i).chart
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    c.mem_maximalAtlas_of_contMDiffOn (A.chartData i).contMDiffOn_chart
      (A.contMDiffOn_chart_symm i)
  obtain ⟨D, hD⟩ := exists_norm_testLocalization_le g A i j
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_of_norm_apply_le hμ hc
    (A.chartSupport i).isCompact (A.chartSupport_subset_target i) D p (F := ℂ) (G := ℝ)
  refine ⟨C, fun β ↦ hC _ _ (A.testLocalization i j β).continuous (fun y hy ↦ ?_) fun x hx ↦ ?_⟩
  · -- The localization vanishes off the chart image of the support of the cutoff.
    by_contra h
    refine hy (A.testLocalization_apply_eq_zero i j β fun hyt ↦ ?_)
    refine image_eq_zero_of_notMem_tsupport fun hy' ↦ h ?_
    rw [SquareChartPartition.coe_chartSupport]
    exact ⟨_, hy', c.right_inv hyt⟩
  · rw [norm_norm]
    exact hD β x hx

include hμ in
/-- The bound `TauCeti.SquareChartPartition.exists_eLpNorm_testLocalization_le` between real
numbers: the `Lᵖ(μ)` norm of a test section is finite. -/
theorem exists_toReal_eLpNorm_testLocalization_le (p : ℝ≥0∞) (i : ι)
    (j : Fin (Module.finrank ℝ F)) :
    ∃ C : ℝ≥0, ∀ β : BundleTest 𝓘(ℝ, CoordinateSpace n) F V,
      (eLpNorm (A.testLocalization i j β) p volume).toReal ≤
        C * (eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric g x (β x)‖) p μ).toReal := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_testLocalization_le g A hμ p i j
  refine ⟨C, fun β ↦ ?_⟩
  have hβ : MemLp (fun x ↦ ‖WithFiberMetric.toWithFiberMetric g x (β x)‖) p μ := by
    have hs := BundleTest.mem_range_toSection.1
      (LinearMap.mem_range_self (BundleTest.toSection ℝ 𝓘(ℝ, CoordinateSpace n) F V) β)
    rw [← WithFiberMetric.tsupport_contMDiffSectionEquiv g] at hs
    simpa using ContMDiffSection.memLp_norm_of_mem_compactlySupported (p := p) (μ := μ)
      (ContMDiffSection.mem_compactlySupported.2 hs)
  rw [← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hβ.eLpNorm_ne_top) (hC β)

end TestLocalization

/-! ### The `H⁰` norm -/

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)

include hμ in
/-- The `H⁰` norm of a smooth section, for the square chart partition of the dual-density bundle of
a finite bundle atlas, is bounded by its `L²` norm: the localizations of the section are fixed
combinations of its test localizations, which are bounded in `L²` by its `L²` norm. -/
private theorem exists_norm_dualDensitySquareChartPartition_ofContMDiffSection_zero_le
    (A : FiniteBundleAtlas (CoordinateSpace n) M F V)
    (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, CoordinateSpace n) M Set.univ)
    (hρ : ρ.IsSubordinate A.dom) :
    ∃ C : ℝ, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯,
      ‖(A.dualDensitySquareChartPartition ρ hρ).ofContMDiffSection 0 u‖ ≤
        C * (eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric g x (u x)‖) 2 μ).toReal := by
  set Q := A.squareChartPartition ρ hρ
  choose K hK using fun l : Fin A.n × Fin (Module.finrank ℝ F) ↦
    exists_toReal_eLpNorm_testLocalization_le g Q hμ 2 l.1 l.2
  obtain ⟨a, ha⟩ : ∃ a : Fin A.n → Fin (Module.finrank ℝ (F →L[ℝ] ℝ)) →
        Fin (Module.finrank ℝ F) → ℝ, ∀ i j,
      A.ofSectionLocalization ρ hρ i j = ∑ l, a i j l • Q.testLocalization i l :=
    ⟨_, fun i j ↦ A.ofSectionLocalization_def ρ hρ i j⟩
  refine ⟨∑ m : Fin A.n × Fin (Module.finrank ℝ (F →L[ℝ] ℝ)),
    ∑ l, |a m.1 m.2 l| * K (m.1, l), fun u ↦ ?_⟩
  rw [← Submodule.norm_coe, Finset.sum_mul]
  refine (PiLp.norm_le_sum_norm _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hsum (φ) : (∑ l, a m.1 m.2 l • Q.testLocalization m.1 l) φ =
      ∑ l, a m.1 m.2 l • Q.testLocalization m.1 l φ := by
    simp
  rw [FiniteBundleAtlas.val_ofContMDiffSection_dualDensitySquareChartPartition, ha, hsum, map_sum,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    SchwartzMap.norm_toBesselPotentialSpaceCLM_zero, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [BundleTest.ofCompactSpace_apply] using hK (m.1, l) (.ofCompactSpace _ F V u)

include hμ in
/-- **The `H⁰` norm of a smooth section is bounded by its `L²` norm.** Let `V` be a smooth real
vector bundle of finite rank over a compact manifold `M`, with a continuous fibre metric `g`, and
let `μ` be a measure on `M` with a smooth positive density. Let `P` be a square chart partition of
the dual-density bundle of `V`, which defines the Sobolev spaces `H^s` of distributional sections of
`V`. The `H⁰` norm of every smooth section `u` of `V` is bounded by a constant times its `L²` norm
`(∫ |u|_g² dμ)^{1/2}`. -/
theorem exists_norm_ofContMDiffSection_zero_le_mul_eLpNorm {κ : Type*} [Fintype κ]
    (P : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) :
    ∃ C : ℝ, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯,
      ‖P.ofContMDiffSection 0 u‖ ≤
        C * (eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric g x (u x)‖) 2 μ).toReal := by
  -- Compare with the partition of a finite bundle atlas, which changes the norm boundedly.
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := CoordinateSpace n) (M := M) (F := F) (V := V)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, CoordinateSpace n)
    isClosed_univ A.dom A.isOpen_dom fun y _ ↦ A.iUnion_dom.symm ▸ Set.mem_univ y
  obtain ⟨C, hC⟩ :=
    exists_norm_dualDensitySquareChartPartition_ofContMDiffSection_zero_le g hμ A ρ hρ
  set e : (A.dualDensitySquareChartPartition ρ hρ).sobolevSpace 0 →L[ℝ] P.sobolevSpace 0 :=
    ((A.dualDensitySquareChartPartition ρ hρ).sobolevSpaceCongr P 0).toContinuousLinearMap
  refine ⟨‖e‖ * C, fun u ↦ ?_⟩
  rw [← (A.dualDensitySquareChartPartition ρ hρ).sobolevSpaceCongr_ofContMDiffSection P 0,
    mul_assoc]
  exact e.le_opNorm_of_le (hC u)

end TauCeti.SquareChartPartition
