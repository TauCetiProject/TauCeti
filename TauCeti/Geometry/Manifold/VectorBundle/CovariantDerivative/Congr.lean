/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Summand

/-!
# Transport of connections along isomorphisms of vector bundles

An isomorphism `φ : V → W` of vector bundles over the same base identifies the connections on `V`
with the connections on `W`: a connection `∇` on `V` corresponds to the connection
`σ ↦ φ (∇ (φ⁻¹ σ))` on `W` (`CovariantDerivative.bundleCongr`). Under this identification smooth
connections correspond to smooth connections, and if `φ` is fibrewise isometric, metric connections
correspond to metric connections.

The transported connection is the connection induced on a direct summand
(`CovariantDerivative.summand`) in the case where the summand is the whole bundle.

## Main definitions

* `CovariantDerivative.bundleCongr`: the bijection between the connections on two isomorphic
  bundles.

## Main results

* `CovariantDerivative.ContMDiffCovariantDerivative.bundleCongr`: transport preserves regularity.
* `CovariantDerivative.isMetricCompatible_bundleCongr_iff`: transport along a fibrewise isometric
  isomorphism preserves and reflects compatibility with the metric.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]

/-- **Transport of connections along an isomorphism of vector bundles** `φ : V → W` which is
differentiable together with its inverse: the connection `∇` on `V` corresponds to the connection
`σ ↦ φ (∇ (φ⁻¹ σ))` on `W`. -/
def bundleCongr (φ : Π x : M, V x ≃L[𝕜] W x)
    (hφ : MDifferentiable I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (φ y)))
    (hφ' : MDifferentiable I (I.prod 𝓘(𝕜, G →L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun z ↦ W z →L[𝕜] V z) y (φ y).symm)) :
    _root_.CovariantDerivative I F V ≃ _root_.CovariantDerivative I G W where
  toFun cov := cov.summand (fun x ↦ (φ x).symm) (fun x ↦ φ x) hφ' (by simp)
  invFun cov := cov.summand (fun x ↦ φ x) (fun x ↦ (φ x).symm) hφ (by simp)
  left_inv cov := by ext σ x v; simp
  right_inv cov := by ext σ x v; simp

variable {φ : Π x : M, V x ≃L[𝕜] W x}
  (hφ : MDifferentiable I (I.prod 𝓘(𝕜, F →L[𝕜] G))
    (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (φ y)))
  (hφ' : MDifferentiable I (I.prod 𝓘(𝕜, G →L[𝕜] F))
    (fun y ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun z ↦ W z →L[𝕜] V z) y (φ y).symm))

/-- The transported connection is `σ ↦ φ (∇ (φ⁻¹ σ))`. -/
@[simp]
theorem bundleCongr_apply (cov : _root_.CovariantDerivative I F V) (σ : Π x : M, W x) (x : M)
    (v : TangentSpace I x) :
    bundleCongr φ hφ hφ' cov σ x v = φ x (cov (fun y ↦ (φ y).symm (σ y)) x v) :=
  cov.summand_apply hφ' _ σ x v

/-- The transport in the other direction is `σ ↦ φ⁻¹ (∇ (φ σ))`. -/
@[simp]
theorem bundleCongr_symm_apply (cov : _root_.CovariantDerivative I G W) (σ : Π x : M, V x) (x : M)
    (v : TangentSpace I x) :
    (bundleCongr φ hφ hφ').symm cov σ x v = (φ x).symm (cov (fun y ↦ φ y (σ y)) x v) :=
  cov.summand_apply hφ _ σ x v

/-- The transport in the other direction is the transport along the inverse isomorphism. -/
theorem bundleCongr_symm :
    (bundleCongr φ hφ hφ').symm = bundleCongr (fun x ↦ (φ x).symm) hφ' (by simpa using hφ) := by
  ext cov σ x v
  simp

/-- The transport of a `C^n` connection along a `C^(n + 1)` isomorphism is `C^n`. -/
theorem ContMDiffCovariantDerivative.bundleCongr [IsManifold I 1 M] {n : ℕ∞ω}
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov n]
    (hφ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + 1)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (φ y)))
    (hφ' : ContMDiff I (I.prod 𝓘(𝕜, G →L[𝕜] F)) (n + 1)
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun z ↦ W z →L[𝕜] V z) y (φ y).symm)) :
    ContMDiffCovariantDerivative (CovariantDerivative.bundleCongr φ (hφ.mdifferentiable (by simp))
      (hφ'.mdifferentiable (by simp)) cov) n :=
  .summand cov hφ' (hφ.of_le le_self_add) _

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle 1 G W I]
  [IsContMDiffRiemannianBundle I 1 G W]
  {φ : Π x : M, V x ≃L[ℝ] W x}

/-- **Transport along a fibrewise isometric isomorphism preserves and reflects metric
connections.** -/
theorem isMetricCompatible_bundleCongr_iff
    (hφ : MDifferentiable I (I.prod 𝓘(ℝ, F →L[ℝ] G))
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun z ↦ V z →L[ℝ] W z) y (φ y)))
    (hφ' : MDifferentiable I (I.prod 𝓘(ℝ, G →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun z ↦ W z →L[ℝ] V z) y (φ y).symm))
    (hinner : ∀ x a b, inner ℝ (φ x a) (φ x b) = inner ℝ a b)
    {cov : _root_.CovariantDerivative I F V} :
    (bundleCongr φ hφ hφ' cov).IsMetricCompatible ↔ cov.IsMetricCompatible := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.summand hφ' _ fun x a b ↦ ?_⟩
  · rw [← (bundleCongr φ hφ hφ').symm_apply_apply cov]
    exact h.summand hφ _ fun x a b ↦ by simpa using hinner x a ((φ x).symm b)
  · simpa using (hinner x ((φ x).symm a) b).symm

end Real

end CovariantDerivative
