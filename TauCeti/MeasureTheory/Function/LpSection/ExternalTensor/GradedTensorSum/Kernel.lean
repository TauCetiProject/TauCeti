/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.ExternalProductBlock.Kernel
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.GradedTensorSum

/-!
# The kernels of the external product block on `L²` sections

Let `T` be a closed densely defined operator from the `L²` sections of `V₀` to those of `V₁` over
`M`, and `S` one from the `L²` sections of `W₀` to those of `W₁` over `N`, whose Hermitian dilations
have eigenbases and finite-dimensional kernels. Their external product block, read on the `L²`
sections of the external tensor products over `M × N`, is an operator

`K : L²(V₀ ⊠ W₀) ⊕ L²(V₁ ⊠ W₁) → L²(V₁ ⊠ W₀) ⊕ L²(V₀ ⊠ W₁)`

(`HilbertBasis.lpSectionExternalProductBlock`). This file identifies the kernels of `K` and `K†`
with

`ker K ≃ (ker T ⊗ ker S) ⊕ (ker T† ⊗ ker S†)`, `ker K† ≃ (ker T† ⊗ ker S) ⊕ (ker T ⊗ ker S†)`,

where a pure tensor `x ⊗ y` corresponds to the pointwise tensor `x ⊠ y`
(`TauCeti.LpSection.prodTmul`).

## Main results

* `HilbertBasis.kerLpSectionExternalProductBlockEquiv`: the kernel of `K`.
* `HilbertBasis.kerAdjointLpSectionExternalProductBlockEquiv`: the kernel of `K†`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9, pp. 526–530.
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

variable {T : LpSection 𝕜 F₀ V₀ 2 μ →ₗ.[𝕜] LpSection 𝕜 F₁ V₁ 2 μ}
  {S : LpSection 𝕜 G₀ W₀ 2 ν →ₗ.[𝕜] LpSection 𝕜 G₁ W₁ 2 ν}
  (hT : T.IsClosed) (hTd : Dense (T.domain : Set (LpSection 𝕜 F₀ V₀ 2 μ)))
  (hS : S.IsClosed) (hSd : Dense (S.domain : Set (LpSection 𝕜 G₀ W₀ 2 ν)))
  (hb : ∀ i, ∃ hi : b i ∈ T.hermitianDilation.domain,
    T.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
  (hc : ∀ j, ∃ hj : c j ∈ S.hermitianDilation.domain,
    S.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
  [FiniteDimensional 𝕜 T.hermitianDilation.ker] [FiniteDimensional 𝕜 S.hermitianDilation.ker]

/-- **The kernel of the external product block on `L²` sections.** For closed densely defined `T`
and `S` whose Hermitian dilations have finite-dimensional kernels and eigenbases `b` and `c`, the
kernel of `K` is `(ker T ⊗ ker S) × (ker T† ⊗ ker S†)`: it consists of the pairs of sums of
pointwise tensors `x ⊠ y` and `x' ⊠ y'` of kernel vectors
(`HilbertBasis.coe_kerLpSectionExternalProductBlockEquiv_symm_apply`). -/
def kerLpSectionExternalProductBlockEquiv :
    (b.lpSectionExternalProductBlock c lam mu).ker ≃ₗ[𝕜]
      ((T.ker ⊗[𝕜] S.ker) × (T†.ker ⊗[𝕜] S†.ker)) :=
  (LinearEquiv.ofEq (b.lpSectionExternalProductBlock c lam mu).ker _
    (congrArg LinearPMap.ker lpSectionExternalProductBlock_eq_arrowCongr)).trans
      (kerArrowCongrExternalProductBlockEquiv _ _ hT hTd hS hSd hb hc)

/-- The inverse of `HilbertBasis.kerLpSectionExternalProductBlockEquiv` includes the components of
`p` into `L²(V₀) ⊗ L²(W₀)` and `L²(V₁) ⊗ L²(W₁)` and reads them as `L²` sections over `M × N`
through `TauCeti.LpSection.completedTensorProdEquiv`, so that `(x ⊗ y, x' ⊗ y')` goes to the pair
of pointwise tensors `(x ⊠ y, x' ⊠ y')`. -/
@[simp]
theorem coe_kerLpSectionExternalProductBlockEquiv_symm_apply
    (p : (T.ker ⊗[𝕜] S.ker) × (T†.ker ⊗[𝕜] S†.ker)) :
    ((kerLpSectionExternalProductBlockEquiv hT hTd hS hSd hb hc).symm p :
        WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₀) (ExternalTensor 𝕜 V₀ W₀) 2 (μ.prod ν) ×
          LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₁) (ExternalTensor 𝕜 V₁ W₁) 2 (μ.prod ν))) =
      WithLp.toLp 2
        (completedTensorProdEquiv ((TensorProduct.map T.ker.subtype S.ker.subtype p.1 :
            LpSection 𝕜 F₀ V₀ 2 μ ⊗[𝕜] LpSection 𝕜 G₀ W₀ 2 ν) :
              Completion (LpSection 𝕜 F₀ V₀ 2 μ ⊗[𝕜] LpSection 𝕜 G₀ W₀ 2 ν)),
          completedTensorProdEquiv ((TensorProduct.map T†.ker.subtype S†.ker.subtype p.2 :
            LpSection 𝕜 F₁ V₁ 2 μ ⊗[𝕜] LpSection 𝕜 G₁ W₁ 2 ν) :
              Completion (LpSection 𝕜 F₁ V₁ 2 μ ⊗[𝕜] LpSection 𝕜 G₁ W₁ 2 ν))) := by
  simp [kerLpSectionExternalProductBlockEquiv]

/-- **The kernel of the adjoint of the external product block on `L²` sections.** Under the
hypotheses of `HilbertBasis.kerLpSectionExternalProductBlockEquiv`, the kernel of `K†` is
`(ker T† ⊗ ker S) × (ker T ⊗ ker S†)`: it consists of the pairs of sums of pointwise tensors
`x' ⊠ y` and `x ⊠ y'` of kernel vectors
(`HilbertBasis.coe_kerAdjointLpSectionExternalProductBlockEquiv_symm_apply`). -/
def kerAdjointLpSectionExternalProductBlockEquiv :
    (b.lpSectionExternalProductBlock c lam mu)†.ker ≃ₗ[𝕜]
      ((T†.ker ⊗[𝕜] S.ker) × (T.ker ⊗[𝕜] S†.ker)) :=
  (LinearEquiv.ofEq (b.lpSectionExternalProductBlock c lam mu)†.ker _
    (congrArg (fun K ↦ K†.ker) lpSectionExternalProductBlock_eq_arrowCongr)).trans
      (kerAdjointArrowCongrExternalProductBlockEquiv _ _ hT hTd hS hSd hb hc)

/-- The inverse of `HilbertBasis.kerAdjointLpSectionExternalProductBlockEquiv` includes the
components of `p` into `L²(V₁) ⊗ L²(W₀)` and `L²(V₀) ⊗ L²(W₁)` and reads them as `L²` sections over
`M × N` through `TauCeti.LpSection.completedTensorProdEquiv`, so that `(x' ⊗ y, x ⊗ y')` goes to the
pair of pointwise tensors `(x' ⊠ y, x ⊠ y')`. -/
@[simp]
theorem coe_kerAdjointLpSectionExternalProductBlockEquiv_symm_apply
    (p : (T†.ker ⊗[𝕜] S.ker) × (T.ker ⊗[𝕜] S†.ker)) :
    ((kerAdjointLpSectionExternalProductBlockEquiv hT hTd hS hSd hb hc).symm p :
        WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ G₀) (ExternalTensor 𝕜 V₁ W₀) 2 (μ.prod ν) ×
          LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ G₁) (ExternalTensor 𝕜 V₀ W₁) 2 (μ.prod ν))) =
      WithLp.toLp 2
        (completedTensorProdEquiv ((TensorProduct.map T†.ker.subtype S.ker.subtype p.1 :
            LpSection 𝕜 F₁ V₁ 2 μ ⊗[𝕜] LpSection 𝕜 G₀ W₀ 2 ν) :
              Completion (LpSection 𝕜 F₁ V₁ 2 μ ⊗[𝕜] LpSection 𝕜 G₀ W₀ 2 ν)),
          completedTensorProdEquiv ((TensorProduct.map T.ker.subtype S†.ker.subtype p.2 :
            LpSection 𝕜 F₀ V₀ 2 μ ⊗[𝕜] LpSection 𝕜 G₁ W₁ 2 ν) :
              Completion (LpSection 𝕜 F₀ V₀ 2 μ ⊗[𝕜] LpSection 𝕜 G₁ W₁ 2 ν))) := by
  simp [kerAdjointLpSectionExternalProductBlockEquiv]

end HilbertBasis
