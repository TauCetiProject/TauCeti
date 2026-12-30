/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import Mathlib.MeasureTheory.Integral.PeakFunction
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner

/-!
# Point masses are limits of dual-density tests

Let `V` be a smooth real vector bundle of finite rank over a Hausdorff `σ`-compact manifold `M`
with a finite-dimensional model, let `x : M`, and let `φ` be a linear functional on the fibre `V x`.
This file constructs a sequence `ψ` of dual-density tests of `V` with

`∫ ψ j (u) → φ (u x)`

for every smooth section `u` of `V`, compactly supported or not
(`TauCeti.DualDensityTest.exists_forall_tendsto_integralDensity_apply`). So a value of a smooth
section is a limit of its pairings as a distributional section.

For a Riemannian metric on `M`, with density `ρ`, and a fibre metric on `V`, the functional `φ` is
the inner product with the value at `x` of a test `w`. Let `bⱼ` be smooth bump functions at `x`
whose supports shrink to `x`, normalized to have integral `1`. Then `ψ j = ⟪bⱼ w, ·⟫ ρ`, and
`∫ ψ j (u)` is the average of the continuous function `⟪w, u⟫` with weight `bⱼ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §1.3 (regularization by convolution) and §6.3 (distribution densities).
-/

public section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- On a Hausdorff manifold with a measure which is finite on compact sets and positive on nonempty
open sets, there are smooth compactly supported functions whose integrals against a continuous
function `h` converge to `h x`. -/
private theorem exists_seq_tendsto_integral_mul {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [FirstCountableTopology M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (x : M) :
    ∃ f : ℕ → C^∞⟮I, M; ℝ⟯, ∀ h : M → ℝ, Continuous h → HasCompactSupport h →
      Tendsto (fun j ↦ ∫ y, f j y * h y ∂μ) atTop (𝓝 (h x)) := by
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  choose b _ hbU using fun j ↦
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hU.mem j)
  have hint (j : ℕ) : Integrable (b j) μ :=
    (b j).continuous.integrable_of_hasCompactSupport (b j).hasCompactSupport
  have hpos (j : ℕ) : 0 < ∫ y, b j y ∂μ :=
    (b j).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (b j).hasCompactSupport
      (fun _ ↦ (b j).nonneg) (x := x) (by simp)
  -- The bump functions vanish off a given neighbourhood of `x` from some index on.
  have hzero {u : Set M} (hu : u ∈ 𝓝 x) : ∀ᶠ j in atTop, ∀ y ∉ u, b j y = 0 := by
    filter_upwards [hU.eventually_subset hu] with j hj y hy
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (hj (hbU j h))
  refine ⟨fun j ↦ (∫ y, b j y ∂μ)⁻¹ • ⟨b j, (b j).contMDiff⟩, fun h hh hhc ↦ ?_⟩
  have hx := (b 0).hasCompactSupport.isCompact
  refine tendsto_integral_peak_smul_of_integrable_of_tendsto (t := tsupport (b 0))
    (φ := fun j y ↦ (∫ y, b j y ∂μ)⁻¹ * b j y) (isClosed_tsupport _).measurableSet
    ?_ hx.measure_ne_top (.of_forall fun j y ↦ mul_nonneg (inv_nonneg.2 (hpos j).le) (b j).nonneg)
    (fun u hu hxu ↦ ?_) ?_ (.of_forall fun j ↦ ((hint j).const_mul _).aestronglyMeasurable)
    (hh.integrable_of_hasCompactSupport hhc) hh.continuousAt
  · exact (b 0).tsupport_mem_nhds
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [hzero (hu.mem_nhds hxu)] with j hj y hy
    simpa [hj y hy] using hε
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hzero (b 0).tsupport_mem_nhds] with j hj
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hj y hy],
      integral_const_mul, inv_mul_cancel₀ (hpos j).ne']

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Point masses are limits of dual-density tests.** For a linear functional `φ` on the fibre of
`V` at `x` there is a sequence of dual-density tests `ψ` of `V` with `∫ ψ j (u) → φ (u x)` for every
smooth section `u` of `V`, compactly supported or not. -/
theorem DualDensityTest.exists_forall_tendsto_integralDensity_apply (x : M) (φ : V x →L[ℝ] ℝ) :
    ∃ ψ : ℕ → DualDensityTest I M F V, ∀ u : Cₛ^∞⟮I; F, V⟯,
      Tendsto (fun j ↦ integralDensity fun y ↦ ψ j y (u y)) atTop (𝓝 (φ (u x))) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  borelize M
  have (x : M) : ContinuousSMul ℝ (V x) := VectorBundle.continuousSMul ℝ F V x
  have (x : M) : IsTopologicalAddGroup (V x) := VectorBundle.isTopologicalAddGroup ℝ F V x
  -- Choose a Riemannian metric on `M` and a fibre metric on `V`. The inner products of the fibres
  -- are defined by `g`, so they agree with `g.inner` by definition.
  obtain ⟨gM⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle gM
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F) (E := V)
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ F V := Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have := VectorBundle.finiteDimensional ℝ F V x
  -- The functional `φ` is the inner product with the value at `x` of a test `w`.
  obtain ⟨w, hw⟩ := BundleTest.exists_apply_eq (I := I) (F := F) x
    ((InnerProductSpace.toDual ℝ (V x)).symm φ)
  obtain ⟨f, hf⟩ := exists_seq_tendsto_integral_mul (I := I) (riemannianVolume I M) x
  refine ⟨fun j ↦ BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero
    (BundleTest.smulLeftCLM (f j) w), fun u ↦ ?_⟩
  have hc := ContMDiffSection.hasCompactSupport_inner (s := BundleTest.toSection ℝ I F V w) (t := u)
    (.inl (BundleTest.mem_range_toSection.1 (LinearMap.mem_range_self _ w)))
  have h := hf _ (ContMDiffSection.continuous_inner (BundleTest.toSection ℝ I F V w) u) hc
  simp only [BundleTest.toSection_apply, hw, InnerProductSpace.toDual_symm_apply] at h
  refine h.congr fun j ↦ ?_
  rw [BundleTest.integralDensity_dualDensityCLE_riemannianDensitySection g fun _ _ _ ↦ rfl]
  simp only [BundleTest.smulLeftCLM_apply, real_inner_smul_left]

end TauCeti
