/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Lp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.IntegralInner
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Sobolev.Pairing
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame

/-!
# Density of the `L²` pairings with smooth sections in `H^{s,p}`

Let `V → M` be a smooth real vector bundle with a smooth fibre metric over a compact manifold `M`
modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`), and `A` a square chart partition of `V`. Through `μ` and the
fibre metric a smooth section `f` of `V` is the functional `φ ↦ ∫ ⟪f, φ⟫ dμ` on the tests of `V`
(`TauCeti.BundleTest.integralInnerL`). This file shows that these functionals are dense in every
Bessel-potential space `H^{s,p}` of `A`, `1 < p < ∞`
(`TauCeti.SquareChartPartition.dense_setOf_besselPotentialToDistribution_eq_integralInnerL`).

The functionals reconstructed from tuples of Schwartz functions are dense in `H^{s,p}`
(`TauCeti.SquareChartPartition.denseRange_besselPotentialReconstruction_toBesselPotentialSpaceCLM`),
and each of them is such an `L²` pairing
(`TauCeti.SquareChartPartition.exists_reconstruction_eq_integralInnerL`). The reconstruction from a
Schwartz function `z` in the slot `(i, j)` is `φ ↦ Re ∫ z(y) χᵢ(cᵢ⁻¹ y) bⱼ*(tᵢ φ(cᵢ⁻¹ y)) dy`, the
pairing of `z` with the localization of `φ` in the `i`-th chart. Changing variables in the chart,
`μ` having a smooth positive density there, it is `φ ↦ ∫ Re w(x) χᵢ(x) bⱼ*(tᵢ φ(x)) dμ(x)` for a
smooth function `w` on `M`
(`TauCeti.exists_integral_inner_eq_integral_inner_cutoffPushforwardSchwartz`).
The fibrewise functional `v ↦ Re w(x) χᵢ(x) bⱼ*(tᵢ v)` is the inner product with
`∑ₗ Re w(x) χᵢ(x) bⱼ*(tᵢ σₗ(x)) σₗ(x)` for a finite Parseval frame `(σₗ)` of `V`
(`IsCompact.exists_sum_inner_smul_apply_eq`), a smooth section.
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace CompactConvergenceCLM Distributions
  SchwartzMap ComplexConjugate InnerProductSpace

namespace TauCeti.SquareChartPartition

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} [Fintype ι] (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) F V)

/-- The localizations of bundle tests take real values. -/
private theorem conj_testLocalization_apply (i : ι) (j : Fin (Module.finrank ℝ F))
    (φ : BundleTest 𝓘(ℝ, CoordinateSpace n) F V) (y : CoordinateSpace n) :
    conj (A.testLocalization i j φ y) = A.testLocalization i j φ y := by
  by_cases hy : y ∈ (A.chartData i).chart.target
  · rw [A.testLocalization_apply_of_mem i j φ hy, Complex.conj_ofReal]
  · rw [A.testLocalization_apply_of_notMem i j φ hy, map_zero]

variable [T2Space M]

/-- The localization `χᵢ bⱼ*(tᵢ φ)` of a test `φ` in the slot `(i, j)`, read on `M`, is a smooth
function `u` whose reading `Φ · (u ∘ cᵢ⁻¹)` in the `i`-th chart is the localization again, for a
cutoff `Φ` in the chart equal to `1` over the support of `χᵢ`. -/
private theorem exists_forall_exists_cutoffPushforwardSchwartz_eq_testLocalization (i : ι)
    (j : Fin (Module.finrank ℝ F))
    (hc : (A.chartData i).chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) :
    ∃ Φ : 𝓓(⟨(A.chartData i).chart.target, (A.chartData i).chart.open_target⟩, ℝ),
      ∀ φ : BundleTest 𝓘(ℝ, CoordinateSpace n) F V,
        ∃ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, (∀ x, u x = ((A.cutoff i x *
          (Module.finBasis ℝ F).repr
            ((A.chartData i).trivialization.continuousLinearMapAt ℝ x (φ x)) j : ℝ) : ℂ)) ∧
          (A.chartData i).chart.cutoffPushforwardSchwartz hc Φ u = A.testLocalization i j φ := by
  obtain ⟨Φ, hΦ⟩ := (A.chartData i).chart.exists_testFunction_forall_mem_eq_one
    (A.isCompact_tsupport_cutoff i) (A.tsupport_cutoff_subset i)
  have hΦc (y : CoordinateSpace n) (hy : y ∈ (A.chartData i).chart.target)
      (hχy : A.cutoff i ((A.chartData i).chart.symm y) ≠ 0) : Φ y = 1 := by
    simpa [(A.chartData i).chart.right_inv hy] using hΦ _ (subset_tsupport _ hχy)
  refine ⟨Φ, fun φ ↦ ?_⟩
  -- The localization read back on `M` through `Φ`.
  set u := (A.chartData i).chart.complexCutoffPullback hc Φ
    (ContMDiffMap.ofContDiff (A.testLocalization i j φ) ((A.testLocalization i j φ).smooth ⊤))
  have hu (x : M) : u x = ((A.cutoff i x * (Module.finBasis ℝ F).repr
      ((A.chartData i).trivialization.continuousLinearMapAt ℝ x (φ x)) j : ℝ) : ℂ) := by
    by_cases hx : x ∈ (A.chartData i).chart.source
    · rw [(A.chartData i).chart.complexCutoffPullback_apply_of_mem hc _ _ hx,
        ContMDiffMap.coe_ofContDiff,
        A.testLocalization_apply_of_mem i j φ ((A.chartData i).chart.map_source hx),
        (A.chartData i).chart.left_inv hx,
        Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
          ((A.chartData i).source_subset hx)]
      by_cases h0 : A.cutoff i x = 0
      · simp [h0]
      · rw [hΦc _ ((A.chartData i).chart.map_source hx)
          (by rwa [(A.chartData i).chart.left_inv hx]), one_smul]
    · rw [(A.chartData i).chart.complexCutoffPullback_apply_of_notMem hc _ _ hx,
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (A.tsupport_cutoff_subset i h)]
      simp
  refine ⟨u, hu, ?_⟩
  ext y
  rw [(A.chartData i).chart.cutoffPushforwardSchwartz_apply]
  by_cases hy : y ∈ (A.chartData i).chart.target
  · rw [hu, A.testLocalization_apply_of_mem i j φ hy,
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
        ((A.chartData i).source_subset ((A.chartData i).chart.map_target hy))]
    by_cases h0 : A.cutoff i ((A.chartData i).chart.symm y) = 0
    · simp [h0]
    · rw [hΦc y hy h0, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (Φ.tsupport_subset h), zero_smul,
      A.testLocalization_apply_of_notMem i j φ hy]

variable [CompactSpace M] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- The reconstruction from a single Schwartz function `z` in the slot `(i, j)`,
`φ ↦ Re ∫ z(y) χᵢ(cᵢ⁻¹ y) bⱼ*(tᵢ φ(cᵢ⁻¹ y)) dy`, is the `L²` pairing with a smooth section. -/
private theorem exists_re_apply_testLocalization_eq_integral_inner
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (i : ι) (j : Fin (Module.finrank ℝ F))
    (z : 𝓢(CoordinateSpace n, ℂ)) :
    ∃ f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯, ∀ φ : BundleTest 𝓘(ℝ, CoordinateSpace n) F V,
      ((z : 𝓢'(CoordinateSpace n, ℂ)) (A.testLocalization i j φ)).re = ∫ x, ⟪f x, φ x⟫ ∂μ := by
  have hc : (A.chartData i).chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2
      ⟨(A.chartData i).contMDiffOn_chart, A.contMDiffOn_chart_symm i⟩
  obtain ⟨Φ, hΦ⟩ := A.exists_forall_exists_cutoffPushforwardSchwartz_eq_testLocalization i j hc
  choose u hu hpush using hΦ
  -- Changing variables in the chart, pairing `z` with the localization is pairing `w` with `u`.
  obtain ⟨w, hw⟩ := exists_integral_inner_eq_integral_inner_cutoffPushforwardSchwartz hc hμ Φ z
  -- A finite Parseval frame `(σₗ)` of `V` turns `x ↦ Re w(x) u_φ(x)` into a pairing with `φ`.
  obtain ⟨N, σ, -, hσ⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := F) (V := V)
  refine ⟨∑ l, (ContMDiffMap.re w * ContMDiffMap.re (u (BundleTest.ofCompactSpace _ F V (σ l))))
    • σ l, fun φ ↦ ?_⟩
  have hint : Integrable (fun x ↦ ⟪w x, u φ x⟫_ℂ) μ :=
    (w.contMDiff.continuous.inner (u φ).contMDiff.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc ((z : 𝓢'(CoordinateSpace n, ℂ)) (A.testLocalization i j φ)).re
      = (∫ y, ⟪z y, (A.chartData i).chart.cutoffPushforwardSchwartz hc Φ (u φ) y⟫_ℂ).re := by
        rw [hpush, SchwartzMap.coe_apply, ← Complex.conj_re, ← integral_conj]
        congr 2
        ext y
        rw [smul_eq_mul, map_mul, conj_testLocalization_apply, RCLike.inner_apply, mul_comm]
    _ = ∫ x, (⟪w x, u φ x⟫_ℂ).re ∂μ := by rw [← hw]; exact (integral_re hint).symm
    _ = ∫ x, ⟪(∑ l, (ContMDiffMap.re w *
          ContMDiffMap.re (u (BundleTest.ofCompactSpace _ F V (σ l)))) • σ l) x, φ x⟫ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        set ℓ := (A.chartData i).trivialization.continuousLinearMapAt ℝ x
        -- `∑ₗ bⱼ*(tᵢ σₗ(x)) ⟪σₗ(x), φ(x)⟫ = bⱼ*(tᵢ φ(x))`, by the Parseval identity.
        have hsum : ∑ l, (Module.finBasis ℝ F).repr (ℓ (σ l x)) j * ⟪σ l x, φ x⟫ =
            (Module.finBasis ℝ F).repr (ℓ (φ x)) j := by
          conv_rhs => rw [← hσ x (mem_univ x) (φ x)]
          simp [map_sum, mul_comm]
        simp only [ContMDiffSection.coe_sum, Finset.sum_apply, ContMDiffSection.smul_apply,
          sum_inner, real_inner_smul_left, ContMDiffMap.coe_mul, Pi.mul_apply,
          ContMDiffMap.re_apply, hu, BundleTest.ofCompactSpace_apply, Complex.ofReal_re]
        rw [RCLike.inner_apply, Complex.re_ofReal_mul, Complex.conj_re, ← hsum, Finset.mul_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Reconstructions of Schwartz tuples are `L²` pairings with smooth sections.** On a compact
manifold, with a finite measure `μ` having a smooth positive density, the functional
`φ ↦ ∑ᵢⱼ Re ∫ zᵢⱼ φᵢⱼ` reconstructed along a square chart partition from Schwartz functions `zᵢⱼ`
is `φ ↦ ∫ ⟪f, φ⟫ dμ` for a smooth section `f`. -/
theorem exists_reconstruction_eq_integralInnerL
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (z : ι × Fin (Module.finrank ℝ F) → 𝓢(CoordinateSpace n, ℂ)) :
    ∃ f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯,
      A.reconstruction (fun k ↦ (z k : 𝓢'(CoordinateSpace n, ℂ))) =
        BundleTest.integralInnerL μ f := by
  choose f hf using fun k : ι × Fin (Module.finrank ℝ F) ↦
    A.exists_re_apply_testLocalization_eq_integral_inner hμ k.1 k.2 (z k)
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  refine ⟨∑ k, f k, ?_⟩
  ext φ
  have hint (k : ι × Fin (Module.finrank ℝ F)) (_ : k ∈ Finset.univ) :
      Integrable (fun x ↦ ⟪f k x, φ x⟫) μ :=
    ContMDiff.integrable_inner_bundle (f k).contMDiff φ.contMDiff (.inr isClosed_closure.isCompact)
  rw [reconstruction_apply, BundleTest.integralInnerL_apply]
  simp only [hf, ContMDiffSection.coe_sum, Finset.sum_apply, sum_inner]
  exact (integral_finsetSum _ hint).symm

/-- **The `L²` pairings with smooth sections are dense in `H^{s,p}`.** On a compact manifold, with
a finite measure `μ` having a smooth positive density and a smooth fibre metric on `V`, the
elements of the Bessel-potential space `H^{s,p}` of a square chart partition of `V` representing a
functional `φ ↦ ∫ ⟪f, φ⟫ dμ` for a smooth section `f` are dense, for every real `s` and
`1 < p < ∞`. -/
theorem dense_setOf_besselPotentialToDistribution_eq_integralInnerL
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    Dense {u : A.besselPotentialSpace s p | ∃ f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯,
      A.besselPotentialToDistribution s p u = BundleTest.integralInnerL μ f} := by
  refine Dense.mono ?_ (A.denseRange_besselPotentialReconstruction_toBesselPotentialSpaceCLM s hp
    hp_top)
  rintro _ ⟨z, rfl⟩
  obtain ⟨f, hf⟩ := A.exists_reconstruction_eq_integralInnerL hμ z
  exact ⟨f, by dsimp only; rw [besselPotentialReconstruction_toBesselPotentialSpaceCLM,
    besselPotentialToDistribution_ofMemBesselPotential, hf]⟩

end TauCeti.SquareChartPartition
