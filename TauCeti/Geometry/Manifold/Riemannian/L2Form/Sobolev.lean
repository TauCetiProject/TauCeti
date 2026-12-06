/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential

import TauCeti.Analysis.Sobolev.BesselPotential.Duality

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
/-- Over the support of the `i`-th cutoff, the frame coordinates of a test form are bounded by its
Gram norm. -/
private theorem exists_abs_repr_le (i : ι)
    (j : Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : BundleTest 𝓘(ℝ, CoordinateSpace n)
        (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)),
      ∀ x ∈ tsupport (A.cutoff i),
        |(Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)).repr
          ((A.chartData i).trivialization ⟨x, β x⟩).2 j| ≤
          C * ‖WithFiberMetric.toWithFiberMetric (formMetric 𝓘(ℝ, CoordinateSpace n) M k) x
            (β x)‖ := by
  set e := (A.chartData i).trivialization
  -- The same trivialization, of the bundle of forms carrying the Gram metric.
  let e' : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (WithFiberMetric (formMetric 𝓘(ℝ, CoordinateSpace n) M k))) := e
  have := (A.chartData i).memTrivializationAtlas
  have : e'.IsLinear ℝ := ⟨fun x hx ↦ e.linear ℝ hx⟩
  have hK : tsupport (A.cutoff i) ⊆ e'.baseSet :=
    (A.tsupport_cutoff_subset i).trans (A.chartData i).source_subset
  obtain ⟨_, C', hC'⟩ := e'.exists_norm_symm_le_and_norm_le_of_isCompact ℝ
    (A.isCompact_tsupport_cutoff i) hK
  set L := LinearMap.toContinuousLinearMap
    ((Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)).coord j)
  refine ⟨‖L‖ * C', by positivity, fun β x hx ↦ ?_⟩
  have h₁ : |(Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)).repr
      (e ⟨x, β x⟩).2 j| = ‖L (e ⟨x, β x⟩).2‖ := by
    simp [L, Module.Basis.coord_apply, Real.norm_eq_abs]
  have h₂ := (hC' x hx (e ⟨x, β x⟩).2).2
  rw [show e'.symm x (e ⟨x, β x⟩).2 = WithFiberMetric.toWithFiberMetric
    (formMetric 𝓘(ℝ, CoordinateSpace n) M k) x (β x) by
      rw [WithFiberMetric.toWithFiberMetric_apply]
      exact e.symm_apply_apply_mk (hK hx) (β x)] at h₂
  rw [h₁, mul_assoc]
  exact (L.le_opNorm _).trans (by gcongr)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- On the `i`-th chart source, the `i`-th test localization of a test form, read on `M`, is
bounded by a multiple of its Gram norm. -/
private theorem exists_norm_testLocalization_le (i : ι)
    (j : Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (β : BundleTest 𝓘(ℝ, CoordinateSpace n)
        (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)),
      ∀ x ∈ (A.chartData i).chart.source, ‖A.testLocalization i j β ((A.chartData i).chart x)‖ ≤
        D * ‖WithFiberMetric.toWithFiberMetric (formMetric 𝓘(ℝ, CoordinateSpace n) M k) x
          (β x)‖ := by
  obtain ⟨Aχ, hAχ⟩ := (A.cutoff i).contMDiff.continuous.bounded_above_of_compact_support
    (A.isCompact_tsupport_cutoff i)
  obtain ⟨C, hC0, hC⟩ := exists_abs_repr_le A i j
  have hAχ0 : 0 ≤ max Aχ 0 := le_max_right _ _
  refine ⟨max Aχ 0 * C, mul_nonneg hAχ0 hC0, fun β x hx ↦ ?_⟩
  rw [A.testLocalization_apply_of_mem i j β ((A.chartData i).chart.map_source hx),
    (A.chartData i).chart.left_inv hx, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_assoc]
  by_cases hχ : A.cutoff i x = 0
  · rw [hχ, abs_zero, zero_mul]
    positivity
  exact mul_le_mul ((Real.norm_eq_abs _).symm.le.trans ((hAχ x).trans (le_max_left _ _)))
    (hC β x (subset_tsupport _ hχ)) (abs_nonneg _) hAχ0

/-- The test localizations of a test form are bounded in `L²` by its `L²` norm: in the chart, its
frame coordinates are bounded by its Gram norm over the compact support of the cutoff, and Lebesgue
measure is bounded there by the Riemannian volume. -/
private theorem exists_eLpNorm_testLocalization_le (i : ι)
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
  obtain ⟨a, -, ha, -, hle, -⟩ := hasSmoothPositiveDensity_riemannianVolume.exists_measure_le_smul
    hc (A.chartSupport i).isCompact (A.chartSupport_subset_target i)
  obtain ⟨D, -, hD⟩ := exists_norm_testLocalization_le A i j
  have hc' : AEMeasurable c ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  refine ⟨(a ^ (1 / (2 : ℝ≥0∞)).toReal).toNNReal * D.toNNReal, fun β ↦ ?_⟩
  set F := A.testLocalization i j β
  set G := fun x ↦ ‖WithFiberMetric.toWithFiberMetric
    (formMetric 𝓘(ℝ, CoordinateSpace n) M k) x (β x)‖
  have hF : AEStronglyMeasurable F
      (((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c) :=
    F.continuous.aestronglyMeasurable
  -- The localization vanishes off the chart image of the support of the cutoff.
  have hsupp : Function.support F ⊆ (A.chartSupport i : Set (CoordinateSpace n)) := fun y hy ↦ by
    by_contra h
    refine hy (A.testLocalization_apply_eq_zero i j β fun hyt ↦ ?_)
    refine image_eq_zero_of_notMem_tsupport fun hy' ↦ h ?_
    rw [SquareChartPartition.coe_chartSupport]
    exact ⟨_, hy', c.right_inv hyt⟩
  have hFc : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source,
      ‖(F ∘ c) x‖ ≤ D * ‖G x‖ :=
    (ae_restrict_iff' c.open_source.measurableSet).2 (.of_forall fun x hx ↦ by
      rw [Function.comp_apply, show ‖G x‖ = G x from Real.norm_of_nonneg (norm_nonneg _)]
      exact hD β x hx)
  calc eLpNorm F 2 volume = eLpNorm F 2 (volume.restrict (A.chartSupport i)) :=
        (eLpNorm_restrict_eq_of_support_subset F.continuous.aestronglyMeasurable hsupp).symm
    _ ≤ a ^ (1 / (2 : ℝ≥0∞)).toReal •
          eLpNorm F 2 (((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c) :=
        eLpNorm_le_of_measure_le_smul hle
    _ = a ^ (1 / (2 : ℝ≥0∞)).toReal •
          eLpNorm (F ∘ c) 2 ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source) := by
        rw [eLpNorm_map_measure hF hc']
    _ ≤ a ^ (1 / (2 : ℝ≥0∞)).toReal • (ENNReal.ofReal D *
          eLpNorm G 2 ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source)) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hF.comp_aemeasurable hc') hFc 2
    _ ≤ a ^ (1 / (2 : ℝ≥0∞)).toReal • (ENNReal.ofReal D *
          eLpNorm G 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)) := by
        grw [eLpNorm_restrict_le G 2 _ c.source]
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal
          (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ha), ENNReal.ofNNReal_toNNReal,
          smul_eq_mul, mul_assoc]

omit [T2Space M] in
/-- The `L²` norm of a test form is the `L²` norm of its Gram norm. -/
private theorem norm_toL2Form_toCompactlySupportedForms
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    ‖compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
        (BundleTest.toCompactlySupportedForms M k β)‖ =
      (eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric
        (formMetric 𝓘(ℝ, CoordinateSpace n) M k) x (β x)‖) 2
        (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)).toReal := by
  rw [compactlySupportedForms.toL2Form_apply, LpSection.norm_ofCompactlySupported]
  simp only [compactlySupportedForms.toContinuousSection_apply,
    BundleTest.toCompactlySupportedForms_apply]

omit [T2Space M] in
/-- The Gram norm of a test form is square integrable. -/
private theorem eLpNorm_toWithFiberMetric_ne_top
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    eLpNorm (fun x ↦ ‖WithFiberMetric.toWithFiberMetric
        (formMetric 𝓘(ℝ, CoordinateSpace n) M k) x (β x)‖) 2
        (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) ≠ (∞ : ℝ≥0∞) := by
  have h := ContMDiffSection.memLp_norm_of_mem_compactlySupported (p := 2)
    (μ := riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
    (compactlySupportedForms.toContinuousSection 𝓘(ℝ, CoordinateSpace n) M k
      (BundleTest.toCompactlySupportedForms M k β)).property
  simp only [compactlySupportedForms.toContinuousSection_apply,
    BundleTest.toCompactlySupportedForms_apply] at h
  exact h.eLpNorm_ne_top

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
      rw [norm_toL2Form_toCompactlySupportedForms, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (eLpNorm_toWithFiberMetric_ne_top β)) (hC l β)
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

end TauCeti
