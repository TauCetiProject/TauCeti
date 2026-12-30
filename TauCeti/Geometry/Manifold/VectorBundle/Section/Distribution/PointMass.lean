/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Geometry.Manifold.Measure.PeakFunction
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff

/-!
# Point masses are limits of dual-density tests

Let `V` be a smooth real vector bundle of finite rank over a Hausdorff `σ`-compact manifold `M`
with a finite-dimensional model, let `x : M`, and let `φ` be a linear functional on the fibre `V x`.
This file constructs a sequence `ψ` of dual-density tests of `V` with

`∫ ψ j (u) → φ (u x)`

for every continuous section `u` of `V`, compactly supported or not
(`TauCeti.DualDensityTest.exists_forall_tendsto_integralDensity_apply`). So a value of a continuous
section is a limit of its pairings as a distributional section.

For a Riemannian metric on `M`, with density `ρ`, and a fibre metric on `V`, the functional `φ` is
the inner product with the value at `x` of a test `w`. Let `bⱼ` be smooth bump functions at `x`
whose supports shrink to `x`, normalized to have integral `1`
(`TauCeti.exists_seq_hasCompactSupport_tendsto_integral_smul`). Then `ψ j = ⟪bⱼ w, ·⟫ ρ`, and
`∫ ψ j (u)` is the average of the continuous function `⟪w, u⟫` with weight `bⱼ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §1.3 (regularization by convolution) and §6.3 (distribution densities).
-/

public section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Point masses are limits of dual-density tests.** For a linear functional `φ` on the fibre of
`V` at `x` there is a sequence of dual-density tests `ψ` of `V` with `∫ ψ j (u) → φ (u x)` for every
continuous section `u` of `V`, compactly supported or not. -/
theorem DualDensityTest.exists_forall_tendsto_integralDensity_apply (x : M) (φ : V x →L[ℝ] ℝ) :
    ∃ ψ : ℕ → DualDensityTest I M F V, ∀ u : Π x, V x,
      Continuous (fun x ↦ TotalSpace.mk' F x (u x)) →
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
  obtain ⟨f, -, hf⟩ :=
    exists_seq_hasCompactSupport_tendsto_integral_smul I (riemannianVolume I M) x
  refine ⟨fun j ↦ BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero
    (BundleTest.smulLeftCLM (f j) w), fun u hu ↦ ?_⟩
  have hwu : Continuous fun y ↦ ⟪w y, u y⟫ := w.contMDiff.continuous.inner_bundle hu
  have hc : HasCompactSupport fun y ↦ ⟪w y, u y⟫ :=
    w.isCompact_tsupport.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun y hy hwy ↦ hy (by simp [hwy]))
  have h := hf hwu
  simp only [hw, InnerProductSpace.toDual_symm_apply] at h
  refine h.congr fun j ↦ ?_
  simp only [smul_eq_mul]
  rw [integral_riemannianVolume_eq_integralDensity_riemannianDensitySection
    (f := fun y ↦ f j y * ⟪w y, u y⟫) ((f j).contMDiff.continuous.mul hwu) hc.mul_left]
  refine congrArg integralDensity (funext fun y ↦ ?_)
  rw [BundleTest.dualDensityCLE_apply_apply, BundleTest.smulLeftCLM_apply, map_smul]
  -- The inner product of the fibre at `y` is `g.inner y` by definition.
  rfl

end TauCeti
