/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth

import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Duality
import TauCeti.Geometry.Manifold.Sobolev.L2
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# `L²` forms in the Sobolev spaces of a square chart partition

Let `M` be a Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, and let
`A` be a square chart partition of the bundle of `k`-forms
(`TauCeti.SquareChartPartition`): finitely many charts with frames and cutoffs `χᵢ` with
`∑ᵢ χᵢ² = 1`, so that `M` is compact. An `L²` form `u` acts on test forms through the metric,
`β ↦ ⟪u, β⟫` (`TauCeti.L2Form.testPairing`), and this functional is `H^s` with respect to `A`
when its localizations `χᵢ uᵢⱼ` in the charts of `A` lie in `H^s(ℝⁿ)`
(`TauCeti.SquareChartPartition.MemSobolev`), with norm `(∑ᵢⱼ ‖χᵢ uᵢⱼ‖²_{H^s})^{1/2}`
(`TauCeti.SquareChartPartition.sobolevSpace`).

This file compares the norm of `L²Ωᵏ(M)` with the norm of `H⁰`. The functional of every `L²` form
is `H⁰` (`TauCeti.L2Form.memSobolev_zero_testPairing`), and the `L²` norm of `u` is bounded by a
constant times the `H⁰` norm of its functional
(`TauCeti.L2Form.exists_norm_le_mul_norm_ofMemSobolev_zero`). Indeed
`⟪u, β⟫ = ∑ᵢⱼ Re ⟨χᵢ uᵢⱼ, βᵢⱼ⟩` for the localizations `βᵢⱼ` of a test form `β`
(`TauCeti.SquareChartPartition.reconstruction_localization`), and `‖βᵢⱼ‖_{L²} ≤ C ‖β‖_{L²}`: in the
`i`-th chart, the frame coordinates of `β` are bounded by its Gram norm over the compact support of
`χᵢ`, and Lebesgue measure is bounded there by the Riemannian volume. Since test forms are dense in
`L²Ωᵏ(M)`, the bound `|⟪u, v⟫| ≤ C ‖u‖_{H⁰} ‖v‖` extends to all `v`, in particular to `v = u`.

Through the compact inclusions between the Sobolev spaces of `A`
(`TauCeti.SquareChartPartition.isCompactOperator_inclusion`), this comparison turns bounds in `H^s`,
`s > 0`, into compactness in `L²Ωᵏ(M)`; for the Hodge Laplacian this is
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent`.

## Main results

* `TauCeti.L2Form.memSobolev_zero_testPairing`: the functional of an `L²` form is `H⁰`.
* `TauCeti.L2Form.exists_norm_le_mul_norm_ofMemSobolev_zero`: the `L²` norm of a form is bounded
  by the `H⁰` norm of its functional.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts,
  local frames and a partition of unity; `H⁰` is `L²`).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal NNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceL2FormSobolev :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

variable {ι : Type*} [Fintype ι]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- On the `i`-th chart source, the `i`-th test localization of a test form, read on `M`, is
bounded by a multiple of its Gram norm: over the support of the `i`-th cutoff, the frame
coordinates of a test form are bounded by its Gram norm. -/
private theorem exists_norm_testLocalization_le (i : ι)
    (j : Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))) :
    ∃ D : ℝ≥0, ∀ (β : BundleTest 𝓘(ℝ, CoordinateSpace n)
        (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)),
      ∀ x ∈ (A.chartData i).chart.source, ‖A.testLocalization i j β ((A.chartData i).chart x)‖ ≤
        D * ‖WithFiberMetric.toWithFiberMetric (formMetric 𝓘(ℝ, CoordinateSpace n) M k) x
          (β x)‖ := by
  set e := (A.chartData i).trivialization
  set g := formMetric 𝓘(ℝ, CoordinateSpace n) M k
  have := (A.chartData i).memTrivializationAtlas
  have hρe : tsupport (A.cutoff i) ⊆ (e.withFiberMetric g).baseSet := by
    rw [Trivialization.baseSet_withFiberMetric]
    exact (A.tsupport_cutoff_subset i).trans (A.chartData i).source_subset
  obtain ⟨D, hD⟩ := (e.withFiberMetric g).exists_norm_mul_norm_continuousLinearMapAt_le
    (A.cutoff i).contMDiff.continuous (A.isCompact_tsupport_cutoff i) hρe
    ((Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)).coord j).toContinuousLinearMap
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

/-- The test localizations of a test form are bounded in `L²` by its `L²` norm: in the chart, its
frame coordinates are bounded by its Gram norm over the compact support of the cutoff, and Lebesgue
measure is bounded there by the Riemannian volume. -/
theorem exists_eLpNorm_testLocalization_le (i : ι)
    (j : Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))) :
    ∃ C : ℝ≥0, ∀ β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x),
      eLpNorm (A.testLocalization i j β) 2 volume ≤
        C * eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric
          (formMetric 𝓘(ℝ, CoordinateSpace n) M k) x (β x)‖) 2
          (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) := by
  set c := (A.chartData i).chart
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    c.mem_maximalAtlas_of_contMDiffOn (A.chartData i).contMDiffOn_chart
      (A.contMDiffOn_chart_symm i)
  obtain ⟨D, hD⟩ := exists_norm_testLocalization_le A i j
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_of_norm_apply_le
    hasSmoothPositiveDensity_riemannianVolume hc (A.chartSupport i).isCompact
    (A.chartSupport_subset_target i) D 2 (F := ℂ) (G := ℝ)
  refine ⟨C, fun β ↦ hC _ _ (A.testLocalization i j β).continuous (fun y hy ↦ ?_) fun x hx ↦ ?_⟩
  · -- The localization vanishes off the chart image of the support of the cutoff.
    by_contra h
    refine hy (A.testLocalization_apply_eq_zero i j β fun hyt ↦ ?_)
    refine image_eq_zero_of_notMem_tsupport fun hy' ↦ h ?_
    rw [SquareChartPartition.coe_chartSupport]
    exact ⟨_, hy', c.right_inv hyt⟩
  · rw [norm_norm]
    exact hD β x hx

/-- The functional of an `L²` form is `H⁰` with respect to every square chart partition of the
bundle of forms. -/
theorem memSobolev_zero_testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) :
    A.MemSobolev 0 (testPairing u) :=
  A.memSobolev_iff_forall_isLocallySobolevAt.2 (isLocallySobolevAt_zero_testPairing u)

/-- **The `L²` norm is bounded by the `H⁰` norm.** For a square chart partition of the bundle of
`k`-forms, the `L²` norm of a `k`-form `u` is bounded by a constant times the `H⁰` norm of its
functional `β ↦ ⟪u, β⟫` on test forms, the norm `(∑ᵢⱼ ‖χᵢ uᵢⱼ‖²_{L²})^{1/2}` of its
localizations. -/
theorem exists_norm_le_mul_norm_ofMemSobolev_zero :
    ∃ C : ℝ, ∀ u : L2Form 𝓘(ℝ, CoordinateSpace n) M k,
      ‖u‖ ≤ C * ‖A.ofMemSobolev 0 (memSobolev_zero_testPairing A u)‖ := by
  choose C hC using fun l : ι × Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) ↦
    exists_eLpNorm_testLocalization_le A l.1 l.2
  refine ⟨∑ l, (C l : ℝ), fun u ↦ ?_⟩
  set w := A.ofMemSobolev 0 (memSobolev_zero_testPairing A u)
  -- The pairing of `u` with a test form `β` is bounded through the localizations of both.
  have htest (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
      |⟪u, compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
        (BundleTest.toCompactlySupportedForms M k β)⟫_ℝ| ≤
        (∑ l, (C l : ℝ)) * ‖w‖ * ‖compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (BundleTest.toCompactlySupportedForms M k β)‖ := by
    rw [← testPairing_eq_inner, ← A.toDistribution_ofMemSobolev 0
      (memSobolev_zero_testPairing A u), SquareChartPartition.toDistribution_apply,
      SquareChartPartition.reconstruction_apply, Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have hl : (eLpNorm (A.testLocalization l.1 l.2 β) 2 volume).toReal ≤
        (C l : ℝ) * ‖compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (BundleTest.toCompactlySupportedForms M k β)‖ := by
      have hβ := compactlySupportedForms.eLpNorm_toWithFiberMetric_ne_top
        (BundleTest.toCompactlySupportedForms M k β)
      rw [compactlySupportedForms.norm_toL2Form, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      simp only [BundleTest.toCompactlySupportedForms_apply] at hβ ⊢
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hβ) (hC l β)
    calc |((w.val l).toDistr (A.testLocalization l.1 l.2 β)).re|
        ≤ ‖(w.val l).toDistr (A.testLocalization l.1 l.2 β)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖w.val l‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-0) 2
          (A.testLocalization l.1 l.2 β)‖ := BesselPotentialSpace.norm_toDistr_apply_le 2 _ _
      _ ≤ ‖w‖ * ((C l : ℝ) * ‖compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (BundleTest.toCompactlySupportedForms M k β)‖) := by
          rw [neg_zero, SchwartzMap.norm_toBesselPotentialSpaceCLM_zero]
          refine mul_le_mul ?_ hl ENNReal.toReal_nonneg (norm_nonneg _)
          rw [← Submodule.norm_coe]
          exact PiLp.norm_apply_le _ l
      _ = _ := by ring
  -- By density of the test forms, the same bound holds for every `L²` form, in particular `u`.
  have hall (v : L2Form 𝓘(ℝ, CoordinateSpace n) M k) :
      |⟪u, v⟫_ℝ| ≤ (∑ l, (C l : ℝ)) * ‖w‖ * ‖v‖ := by
    refine compactlySupportedForms.denseRange_toL2Form.induction_on v
      (isClosed_le (by fun_prop) (by fun_prop)) fun α ↦ ?_
    rw [← (BundleTest.toCompactlySupportedForms M k).apply_symm_apply α]
    exact htest _
  have hu := hall u
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at hu
  rcases (norm_nonneg u).eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_right (by nlinarith) h

end L2Form

/-! ### The `H⁰` norm of a smooth form is bounded by its `L²` norm -/

namespace SquareChartPartition

variable [CompactSpace M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The localizations of a smooth form along the square chart partition of the dual-density bundle
of a finite bundle atlas are its localizations as a test section. -/
private theorem val_dualDensitySquareChartPartition_ofContMDiffSection
    (A : FiniteBundleAtlas (CoordinateSpace n) M (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))
    (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, CoordinateSpace n) M Set.univ)
    (hρ : ρ.IsSubordinate A.dom) (s : ℝ) (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) (m) :
    ((A.dualDensitySquareChartPartition ρ hρ).ofContMDiffSection s
        (SmoothBundleForm.toContMDiffSection θ)).val m =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (A.ofSectionLocalization ρ hρ m.1 m.2
        (BundleTest.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) _ _
          (SmoothBundleForm.toContMDiffSection θ))) := by
  set Pₐ := A.dualDensitySquareChartPartition ρ hρ
  set u := SmoothBundleForm.toContMDiffSection θ
  set φ := BundleTest.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) _ _ u
  have hφ : BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n)
      (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) φ =
        BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n)
          (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) u := by
    congr 1
    exact funext fun x ↦ BundleTest.ofCompactSpace_apply u x
  have hmem : Pₐ.MemSobolev s (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n)
      (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) φ) :=
    hφ ▸ Pₐ.memSobolev_ofSection s u
  have hu : Pₐ.ofContMDiffSection s u = Pₐ.ofMemSobolev s hmem :=
    Pₐ.toDistribution_injective s (by simp [hφ])
  refine BesselPotentialSpace.ext ?_
  rw [hu, ofMemSobolev_apply, TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, FiniteBundleAtlas.localization_ofSection]

/-- The `H⁰` norm of a smooth form, for the square chart partition of the dual-density bundle of
a finite bundle atlas, is bounded by its `L²` norm: the localizations of the form are fixed
combinations of its test localizations, which are bounded in `L²` by its `L²` norm. -/
private theorem exists_norm_dualDensitySquareChartPartition_ofContMDiffSection_zero_le
    (A : FiniteBundleAtlas (CoordinateSpace n) M (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))
    (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, CoordinateSpace n) M Set.univ)
    (hρ : ρ.IsSubordinate A.dom) :
    ∃ C : ℝ, ∀ θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      ‖(A.dualDensitySquareChartPartition ρ hρ).ofContMDiffSection 0
          (SmoothBundleForm.toContMDiffSection θ)‖ ≤
        C * ‖compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k θ)‖ := by
  set Pₐ := A.dualDensitySquareChartPartition ρ hρ
  set Qₐ := A.squareChartPartition ρ hρ
  choose K hK using fun l : Fin A.n × Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) ↦
    L2Form.exists_eLpNorm_testLocalization_le Qₐ l.1 l.2
  obtain ⟨a, ha⟩ : ∃ a : Fin A.n → Fin (Module.finrank ℝ
      ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) →
        Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) → ℝ, ∀ i j,
      A.ofSectionLocalization ρ hρ i j = ∑ l, a i j l • Qₐ.testLocalization i l :=
    ⟨_, fun i j ↦ A.ofSectionLocalization_def ρ hρ i j⟩
  set D : Fin A.n × Fin (Module.finrank ℝ ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) → ℝ :=
    fun m ↦ ∑ l, |a m.1 m.2 l| * K (m.1, l)
  refine ⟨√(∑ m, D m ^ 2), fun θ ↦ ?_⟩
  set u := SmoothBundleForm.toContMDiffSection θ
  set φ := BundleTest.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) _ _ u
  set L := ‖compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
    (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k θ)‖
  -- Each localization of `θ` along `Pₐ` is bounded in `L²` by `D m` times the `L²` norm of `θ`.
  have hloc (m) : ‖(Pₐ.ofContMDiffSection 0 u).val m‖ ≤ D m * L := by
    have hsum : (∑ l, a m.1 m.2 l • Qₐ.testLocalization m.1 l) φ =
        ∑ l, a m.1 m.2 l • Qₐ.testLocalization m.1 l φ := by
      simp
    rw [val_dualDensitySquareChartPartition_ofContMDiffSection, ha, hsum, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      SchwartzMap.norm_toBesselPotentialSpaceCLM_zero, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hθ := compactlySupportedForms.eLpNorm_toWithFiberMetric_ne_top
      (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k θ)
    rw [show L = _ from compactlySupportedForms.norm_toL2Form _, ← ENNReal.coe_toReal,
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hθ) ((hK (m.1, l) φ).trans ?_)
    simp [φ, u]
  have hsq : ‖Pₐ.ofContMDiffSection 0 u‖ ^ 2 ≤ (√(∑ m, D m ^ 2) * L) ^ 2 := by
    rw [← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hloc m) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- **The `H⁰` norm of a smooth form is bounded by its `L²` norm.** Let `P` be a square chart
partition of the dual-density bundle of the bundle of `k`-forms, which defines the Sobolev spaces
`H^s` of distributional `k`-forms. The `H⁰` norm of every smooth `k`-form `θ` is bounded by a
constant times its `L²` norm `(∫ |θ|² dvol)^{1/2}`. This is the converse of
`TauCeti.L2Form.exists_norm_le_mul_norm_ofMemSobolev_zero`. -/
theorem exists_norm_ofContMDiffSection_zero_le_norm_toL2Form {κ : Type*} [Fintype κ]
    (P : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) :
    ∃ C : ℝ, ∀ θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      ‖P.ofContMDiffSection 0 (SmoothBundleForm.toContMDiffSection θ)‖ ≤
        C * ‖compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k θ)‖ := by
  -- Compare with the partition of a finite bundle atlas, which changes the norm boundedly.
  obtain ⟨A, -⟩ := FiniteBundleAtlas.exists_closure_dom_subset (E := CoordinateSpace n)
    (F := CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)
    (fun _ ↦ Set.univ) (fun _ ↦ isOpen_univ) fun _ ↦ Set.mem_univ _
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, CoordinateSpace n)
    isClosed_univ A.dom A.isOpen_dom fun y _ ↦ A.iUnion_dom.symm ▸ Set.mem_univ y
  obtain ⟨C, hC⟩ := exists_norm_dualDensitySquareChartPartition_ofContMDiffSection_zero_le A ρ hρ
  set e : (A.dualDensitySquareChartPartition ρ hρ).sobolevSpace 0 →L[ℝ] P.sobolevSpace 0 :=
    ((A.dualDensitySquareChartPartition ρ hρ).sobolevSpaceCongr P 0).toContinuousLinearMap
  refine ⟨‖e‖ * C, fun θ ↦ ?_⟩
  rw [← (A.dualDensitySquareChartPartition ρ hρ).sobolevSpaceCongr_ofContMDiffSection P 0,
    mul_assoc]
  exact e.le_opNorm_of_le (hC θ)

end SquareChartPartition

end TauCeti
