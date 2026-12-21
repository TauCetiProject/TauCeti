/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.GradedTensorSum
import TauCeti.Topology.Algebra.Module.LinearPMap.ArrowCongr

/-!
# Graph cores on external tensor product bundles

The unitary identification of completed tensors with square-integrable sections
takes a tensor core of the external product block to the span of pairs of pointwise
external products. In particular, approximation in the graph norm can be tested
using sections constructed separately on the two bases.
-/

public section

noncomputable section

open Bundle MeasureTheory UniformSpace TensorProduct LinearPMap
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]
  {M N : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [SecondCountableTopology M] [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
  [SecondCountableTopology N]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {V₀ : M → Type*} [∀ x, NormedAddCommGroup (V₀ x)] [∀ x, InnerProductSpace 𝕜 (V₀ x)]
  [∀ x, FiniteDimensional 𝕜 (V₀ x)] [TopologicalSpace (TotalSpace F₀ V₀)] [FiberBundle F₀ V₀]
  [VectorBundle 𝕜 F₀ V₀] [TauCeti.ContinuousFiberNorm F₀ V₀]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {V₁ : M → Type*} [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace 𝕜 (V₁ x)]
  [∀ x, FiniteDimensional 𝕜 (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁]
  [VectorBundle 𝕜 F₁ V₁] [TauCeti.ContinuousFiberNorm F₁ V₁]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace 𝕜 G₀] [FiniteDimensional 𝕜 G₀]
  {W₀ : N → Type*} [∀ y, NormedAddCommGroup (W₀ y)] [∀ y, InnerProductSpace 𝕜 (W₀ y)]
  [∀ y, FiniteDimensional 𝕜 (W₀ y)] [TopologicalSpace (TotalSpace G₀ W₀)] [FiberBundle G₀ W₀]
  [VectorBundle 𝕜 G₀ W₀] [TauCeti.ContinuousFiberNorm G₀ W₀]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [FiniteDimensional 𝕜 G₁]
  {W₁ : N → Type*} [∀ y, NormedAddCommGroup (W₁ y)] [∀ y, InnerProductSpace 𝕜 (W₁ y)]
  [∀ y, FiniteDimensional 𝕜 (W₁ y)] [TopologicalSpace (TotalSpace G₁ W₁)] [FiberBundle G₁ W₁]
  [VectorBundle 𝕜 G₁ W₁] [TauCeti.ContinuousFiberNorm G₁ W₁]
  {μ : Measure M} {ν : Measure N} [SigmaFinite μ] [SigmaFinite ν]

namespace HilbertBasis

open TauCeti TauCeti.LpSection

variable {ι κ : Type*}
variable {b : HilbertBasis ι 𝕜 (WithLp 2 (LpSection 𝕜 F₀ V₀ 2 μ × LpSection 𝕜 F₁ V₁ 2 μ))}
  {c : HilbertBasis κ 𝕜 (WithLp 2 (LpSection 𝕜 G₀ W₀ 2 ν × LpSection 𝕜 G₁ W₁ 2 ν))}
  {lam : ι → ℝ} {mu : κ → ℝ}

/-- Transport a graph core spanned by pairs of diagonal tensors to the corresponding
pointwise products on the product base. -/
theorem hasCore_lpSectionExternalProductBlock
    {X : Set (WithLp 2 (LpSection 𝕜 F₀ V₀ 2 μ × LpSection 𝕜 F₁ V₁ 2 μ))}
    {Y : Set (WithLp 2 (LpSection 𝕜 G₀ W₀ 2 ν × LpSection 𝕜 G₁ W₁ 2 ν))}
    (h : (b.externalProductBlock c lam mu).HasCore (Submodule.span 𝕜 (Set.image2
      (fun x y ↦ WithLp.toLp 2 (((x.fst ⊗ₜ[𝕜] y.fst : _ ⊗[𝕜] _) : Completion _),
        ((x.snd ⊗ₜ[𝕜] y.snd : _ ⊗[𝕜] _) : Completion _))) X Y))) :
    (b.lpSectionExternalProductBlock c lam mu).HasCore (Submodule.span 𝕜
      (Set.image2 (fun x y ↦ WithLp.toLp 2 (LpSection.prodTmul x.fst y.fst,
        LpSection.prodTmul x.snd y.snd)) X Y)) := by
  rw [lpSectionExternalProductBlock_eq_arrowCongr]
  have ht := h.arrowCongr
    (LinearIsometryEquiv.withLpProdCongr 2
      (completedTensorProdEquiv (𝕜 := 𝕜) (F := F₀) (G := G₀) (V := V₀) (W := W₀)
        (μ := μ) (ν := ν))
      (completedTensorProdEquiv (𝕜 := 𝕜) (F := F₁) (G := G₁) (V := V₁) (W := W₁)
        (μ := μ) (ν := ν))).toContinuousLinearEquiv
    (LinearIsometryEquiv.withLpProdCongr 2
      (completedTensorProdEquiv (𝕜 := 𝕜) (F := F₁) (G := G₀) (V := V₁) (W := W₀)
        (μ := μ) (ν := ν))
      (completedTensorProdEquiv (𝕜 := 𝕜) (F := F₀) (G := G₁) (V := V₀) (W := W₁)
        (μ := μ) (ν := ν))).toContinuousLinearEquiv
  rw [Submodule.map_span, Set.image_image2] at ht
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.withLpProdCongr_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, completedTensorProdEquiv_coe_tmul] at ht
  exact ht

end HilbertBasis
