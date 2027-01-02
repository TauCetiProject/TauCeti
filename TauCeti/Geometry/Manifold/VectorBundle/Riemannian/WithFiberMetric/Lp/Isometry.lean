/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric.Lp.Basic
public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric.Isometry

/-!
# `Lᵖ` sections of a Riemannian bundle and of the copy carrying its metric

Let `V` be a vector bundle whose fibres carry inner products, and let `G` be a continuous Riemannian
metric on `V` consisting of these inner products. The identity of the fibres is an isometry onto the
copy `TauCeti.WithFiberMetric G` of `V` (`TauCeti.WithFiberMetric.toWithFiberMetricₗᵢ`), so the
spaces of `Lᵖ` sections of `V` and of the copy are the same
(`TauCeti.WithFiberMetric.lpSectionEquiv`). The equivalence sends the class of a smooth section to
its class (`TauCeti.WithFiberMetric.lpSectionEquiv_ofCompactlySupported`). It transports statements
about `Lᵖ` sections of a bundle with a metric given as data to the fibre norms of `V`.
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace

namespace TauCeti.WithFiberMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [MeasurableSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]
  (μ : Measure B) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (G : ContinuousRiemannianMetric F V) (hG : ∀ x (v w : V x), G.inner x v w = ⟪v, w⟫_ℝ)

/-- The identity of sections, as a linear isometric equivalence from the `Lᵖ` sections of a
Riemannian bundle `V` onto those of the copy of `V` carrying the metric `G`, when `G` consists of
the inner products of the fibres. -/
def lpSectionEquiv : LpSection ℝ F V p μ ≃ₗᵢ[ℝ] LpSection ℝ F (WithFiberMetric G) p μ :=
  LpSection.compBundleMapEquiv p (.id μ) (.id μ)
    (fun x ↦ (toWithFiberMetricₗᵢ G hG x).toLinearIsometry)
    (fun x ↦ (toWithFiberMetricₗᵢ G hG x).symm.toLinearIsometry)
    ((isContinuousBundleMap_toWithFiberMetricₗᵢ G hG).aestronglyMeasurableBundleMap
      aemeasurable_id)
    ((isContinuousBundleMap_toWithFiberMetricₗᵢ_symm G hG).aestronglyMeasurableBundleMap
      aemeasurable_id)
    (fun s x ↦ (toWithFiberMetricₗᵢ G hG x).symm_apply_apply (s x))
    (fun s x ↦ (toWithFiberMetricₗᵢ G hG x).apply_symm_apply (s x))

/-- The equivalence of `Lᵖ` sections does not change representatives. -/
theorem coeFn_lpSectionEquiv (u : LpSection ℝ F V p μ) :
    ∀ᵐ x ∂μ, lpSectionEquiv μ p G hG u x = toWithFiberMetric G x (u x) :=
  (LpSection.coeFn_compBundleMapEquiv (.id μ) (.id μ)
    ((isContinuousBundleMap_toWithFiberMetricₗᵢ G hG).aestronglyMeasurableBundleMap
      aemeasurable_id)
    ((isContinuousBundleMap_toWithFiberMetricₗᵢ_symm G hG).aestronglyMeasurableBundleMap
      aemeasurable_id)
    (fun s x ↦ (toWithFiberMetricₗᵢ G hG x).symm_apply_apply (s x))
    (fun s x ↦ (toWithFiberMetricₗᵢ G hG x).apply_symm_apply (s x)) u).mono fun x hx ↦
      hx.trans (toWithFiberMetricₗᵢ_apply G hG x (u x))

/-- The equivalence of `Lᵖ` sections sends the class of a smooth section over a compact manifold to
its class. -/
@[simp]
theorem lpSectionEquiv_ofCompactlySupported [CompactSpace B] [IsFiniteMeasure μ]
    (σ : Cₛ^∞⟮IB; F, V⟯) :
    lpSectionEquiv μ p G hG (LpSection.ofCompactlySupported ℝ IB p μ ⟨σ, by simp⟩) =
      toLp μ p G σ := by
  refine LpSection.ext _ _ ?_
  filter_upwards [coeFn_lpSectionEquiv μ p G hG
      (LpSection.ofCompactlySupported ℝ IB p μ ⟨σ, by simp⟩),
    LpSection.coeFn_ofCompactlySupported (𝕜 := ℝ) (p := p) (μ := μ)
      (⟨σ, by simp⟩ : compactlySupported IB F ∞ V), coeFn_toLp μ p G σ] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end TauCeti.WithFiberMetric
