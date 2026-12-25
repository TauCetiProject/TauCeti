/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Action.GradedTensorSum
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GradedTensorSum.KernelCokernel

/-!
# The kernel and cokernel of the external product block on `L²` sections

Let groups `G` and `H` act isometrically on Hermitian bundles `V₀, V₁ → M` and `W₀, W₁ → N`,
preserving measures on the bases, and let `A : L²(V₀) → L²(V₁)` and `B : L²(W₀) → L²(W₁)` be closed
densely defined operators with closed range commuting with the actions, whose Hermitian dilations
have finite-dimensional kernels and Hilbert bases of eigenvectors. The external product block

`K = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] : L²(V₀ ⊠ W₀) ⊕ L²(V₁ ⊠ W₁) → L²(V₁ ⊠ W₀) ⊕ L²(V₀ ⊠ W₁)`

(`HilbertBasis.lpSectionExternalProductBlock`) commutes with the actions of `G × H` on the `L²`
sections over `M × N`. This file identifies its kernel and cokernel, as representations of
`G × H`:

`ker K ≅ (ker A ⊠ ker B) ⊕ (coker A ⊠ coker B)` and
`coker K ≅ (coker A ⊠ ker B) ⊕ (ker A ⊠ coker B)`.

The identifications are given by the pointwise tensor products `(f ⊠ g) (x, y) = f x ⊗ g y` of
sections (`TauCeti.LpSection.prodTmul`). They are those of
`HilbertBasis.externalProductBlockKerEquiv` and `HilbertBasis.externalProductBlockCokerEquiv`,
for the unitaries `L²(V) ⊗̂ L²(W) ≃ L²(V ⊠ W)` (`TauCeti.LpSection.completedTensorProdEquiv`).

## Main declarations

* `HilbertBasis.lpSectionExternalProductBlockKerEquiv`: the kernel of `K`.
* `HilbertBasis.coe_lpSectionExternalProductBlockKerEquiv_apply_tmul`: it sends
  `(x ⊗ y, [x'] ⊗ [y'])` to `(x ⊠ y, x' ⊠ y')`, for `x' ∈ ker A†` and `y' ∈ ker B†`.
* `HilbertBasis.lpSectionExternalProductBlockCokerEquiv`: the cokernel of `K`.
* `HilbertBasis.lpSectionExternalProductBlockCokerEquiv_apply_tmul`: it sends
  `([v] ⊗ y, x ⊗ [w])` to the class of `(v ⊠ y, x ⊠ w)`, for all sections `v` and `w`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the kernel and cokernel of the product of a `G`-equivariant and an `H`-equivariant
  elliptic operator).
-/

public section

noncomputable section

open Bundle MeasureTheory UniformSpace LinearPMap
open scoped TensorProduct TauCeti.IndependentProd InnerProductSpace

namespace HilbertBasis

open TauCeti TauCeti.IsometricBundleAction ContRepresentation

variable {𝕜 : Type*} [RCLike 𝕜]
  {M N : Type*} [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M} {ν : Measure N}
  [SigmaFinite μ] [SigmaFinite ν] {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]
  [TopologicalSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [TopologicalSpace N] [OpensMeasurableSpace N] [SecondCountableTopology N]
  {hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ} {hν : ∀ h : H, MeasurePreserving (h • ·) ν ν}
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {V₀ : M → Type*} [∀ x, NormedAddCommGroup (V₀ x)] [∀ x, InnerProductSpace 𝕜 (V₀ x)]
  [∀ x, FiniteDimensional 𝕜 (V₀ x)] [TopologicalSpace (TotalSpace F₀ V₀)] [FiberBundle F₀ V₀]
  [VectorBundle 𝕜 F₀ V₀] [ContinuousFiberNorm F₀ V₀]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {V₁ : M → Type*} [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace 𝕜 (V₁ x)]
  [∀ x, FiniteDimensional 𝕜 (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁]
  [VectorBundle 𝕜 F₁ V₁] [ContinuousFiberNorm F₁ V₁]
  {F₀' : Type*} [NormedAddCommGroup F₀'] [NormedSpace 𝕜 F₀'] [FiniteDimensional 𝕜 F₀']
  {W₀ : N → Type*} [∀ y, NormedAddCommGroup (W₀ y)] [∀ y, InnerProductSpace 𝕜 (W₀ y)]
  [∀ y, FiniteDimensional 𝕜 (W₀ y)] [TopologicalSpace (TotalSpace F₀' W₀)] [FiberBundle F₀' W₀]
  [VectorBundle 𝕜 F₀' W₀] [ContinuousFiberNorm F₀' W₀]
  {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] [FiniteDimensional 𝕜 F₁']
  {W₁ : N → Type*} [∀ y, NormedAddCommGroup (W₁ y)] [∀ y, InnerProductSpace 𝕜 (W₁ y)]
  [∀ y, FiniteDimensional 𝕜 (W₁ y)] [TopologicalSpace (TotalSpace F₁' W₁)] [FiberBundle F₁' W₁]
  [VectorBundle 𝕜 F₁' W₁] [ContinuousFiberNorm F₁' W₁]
  {Φ₀ : IsometricBundleAction 𝕜 F₀ V₀ G} {Φ₁ : IsometricBundleAction 𝕜 F₁ V₁ G}
  {Ψ₀ : IsometricBundleAction 𝕜 F₀' W₀ H} {Ψ₁ : IsometricBundleAction 𝕜 F₁' W₁ H}
  {ι κ : Type*} {A : LpSection 𝕜 F₀ V₀ 2 μ →ₗ.[𝕜] LpSection 𝕜 F₁ V₁ 2 μ}
  {B : LpSection 𝕜 F₀' W₀ 2 ν →ₗ.[𝕜] LpSection 𝕜 F₁' W₁ 2 ν}
  {b : HilbertBasis ι 𝕜 (WithLp 2 (LpSection 𝕜 F₀ V₀ 2 μ × LpSection 𝕜 F₁ V₁ 2 μ))}
  {c : HilbertBasis κ 𝕜 (WithLp 2 (LpSection 𝕜 F₀' W₀ 2 ν × LpSection 𝕜 F₁' W₁ 2 ν))}
  {lam : ι → ℝ} {mu : κ → ℝ}
  (hA : A.IsClosed) (hAd : Dense (A.domain : Set (LpSection 𝕜 F₀ V₀ 2 μ))) (hB : B.IsClosed)
  (hBd : Dense (B.domain : Set (LpSection 𝕜 F₀' W₀ 2 ν)))
  (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
    A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
  (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
    B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
  (hAπ : A.IsEquivariant (Φ₀.lpSectionRepresentation hμ 2) (Φ₁.lpSectionRepresentation hμ 2))
  (hBρ : B.IsEquivariant (Ψ₀.lpSectionRepresentation hν 2) (Ψ₁.lpSectionRepresentation hν 2))
  (hRA : _root_.IsClosed (LinearMap.range A.toFun : Set (LpSection 𝕜 F₁ V₁ 2 μ)))
  (hRB : _root_.IsClosed (LinearMap.range B.toFun : Set (LpSection 𝕜 F₁' W₁ 2 ν)))
  [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker]
  (hK : (b.lpSectionExternalProductBlock c lam mu).IsEquivariant
      (((Φ₀.externalTensor Ψ₀).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₁.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2))
      (((Φ₁.externalTensor Ψ₀).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₀.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2)))

/-- **The kernel of the external product block on `L²` sections**, as a representation of `G × H`:

`ker K ≅ (ker A ⊠ ker B) ⊕ (coker A ⊠ coker B)`,

where the cokernels are those of `A` and `B` as intertwining maps on their graph spaces
(`LinearPMap.graphSndIntertwiningMap`). -/
def lpSectionExternalProductBlockKerEquiv :
    Representation.Equiv
      ((hAπ.kerRepresentation.toRepresentation.externalTensor
          hBρ.kerRepresentation.toRepresentation).prod
        ((graphSndIntertwiningMap hAπ).cokerRepresentation.toRepresentation.externalTensor
          (graphSndIntertwiningMap hBρ).cokerRepresentation.toRepresentation))
      hK.kerRepresentation.toRepresentation :=
  externalProductBlockKerEquiv hA hAd hB hBd hb hc hAπ hBρ
    (Φ₀.isUnitary_lpSectionRepresentation hμ) (Φ₁.isUnitary_lpSectionRepresentation hμ)
    (Ψ₀.isUnitary_lpSectionRepresentation hν) (Ψ₁.isUnitary_lpSectionRepresentation hν) _ _
    (withLpProdCongr_completedTensorProdEquiv_withLpProd_apply (hμ := hμ) (hν := hν) Φ₀ Ψ₀ Φ₁ Ψ₁)
    lpSectionExternalProductBlock_eq_arrowCongr hRA hRB hK

/-- `HilbertBasis.lpSectionExternalProductBlockKerEquiv` sends `(x ⊗ y, [x'] ⊗ [y'])`, for
`x ∈ ker A`, `y ∈ ker B`, `x' ∈ ker A†` and `y' ∈ ker B†`, to the pair of pointwise tensor products
`(x ⊠ y, x' ⊠ y')`. -/
@[simp]
theorem coe_lpSectionExternalProductBlockKerEquiv_apply_tmul (x : A.ker) (y : B.ker) (x' : A†.ker)
    (y' : B†.ker) :
    (lpSectionExternalProductBlockKerEquiv hA hAd hB hBd hb hc hAπ hBρ hRA hRB hK
        (x ⊗ₜ y, Submodule.Quotient.mk (x' : LpSection 𝕜 F₁ V₁ 2 μ) ⊗ₜ
          Submodule.Quotient.mk (y' : LpSection 𝕜 F₁' W₁ 2 ν)) :
      WithLp 2 (LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ F₀') (ExternalTensor 𝕜 V₀ W₀) 2 (μ.prod ν) ×
        LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ F₁') (ExternalTensor 𝕜 V₁ W₁) 2 (μ.prod ν))) =
      WithLp.toLp 2 (LpSection.prodTmul (x : LpSection 𝕜 F₀ V₀ 2 μ) (y : LpSection 𝕜 F₀' W₀ 2 ν),
        LpSection.prodTmul (x' : LpSection 𝕜 F₁ V₁ 2 μ) (y' : LpSection 𝕜 F₁' W₁ 2 ν)) := by
  refine (coe_externalProductBlockKerEquiv_apply_tmul hA hAd hB hBd hb hc hAπ hBρ
    (Φ₀.isUnitary_lpSectionRepresentation hμ) (Φ₁.isUnitary_lpSectionRepresentation hμ)
    (Ψ₀.isUnitary_lpSectionRepresentation hν) (Ψ₁.isUnitary_lpSectionRepresentation hν) _ _
    (withLpProdCongr_completedTensorProdEquiv_withLpProd_apply (hμ := hμ) (hν := hν) Φ₀ Ψ₀ Φ₁ Ψ₁)
    lpSectionExternalProductBlock_eq_arrowCongr hRA hRB hK x y x' y').trans ?_
  simp

variable (hRK : _root_.IsClosed
  (LinearMap.range (b.lpSectionExternalProductBlock c lam mu).toFun : Set (WithLp 2
    (LpSection 𝕜 (ProjectiveTensor 𝕜 F₁ F₀') (ExternalTensor 𝕜 V₁ W₀) 2 (μ.prod ν) ×
      LpSection 𝕜 (ProjectiveTensor 𝕜 F₀ F₁') (ExternalTensor 𝕜 V₀ W₁) 2 (μ.prod ν)))))

/-- **The cokernel of the external product block on `L²` sections**, as a representation of
`G × H`:

`coker K ≅ (coker A ⊠ ker B) ⊕ (ker A ⊠ coker B)`,

where the cokernels are those of `K`, `A` and `B` as intertwining maps on their graph spaces
(`LinearPMap.graphSndIntertwiningMap`). -/
def lpSectionExternalProductBlockCokerEquiv :
    Representation.Equiv
      (((graphSndIntertwiningMap hAπ).cokerRepresentation.toRepresentation.externalTensor
          hBρ.kerRepresentation.toRepresentation).prod
        (hAπ.kerRepresentation.toRepresentation.externalTensor
          (graphSndIntertwiningMap hBρ).cokerRepresentation.toRepresentation))
      (graphSndIntertwiningMap hK).cokerRepresentation.toRepresentation :=
  externalProductBlockCokerEquiv hA hAd hB hBd hb hc hAπ hBρ
    (Φ₀.isUnitary_lpSectionRepresentation hμ) (Φ₁.isUnitary_lpSectionRepresentation hμ)
    (Ψ₀.isUnitary_lpSectionRepresentation hν) (Ψ₁.isUnitary_lpSectionRepresentation hν) _ _
    (withLpProdCongr_completedTensorProdEquiv_withLpProd_apply (hμ := hμ) (hν := hν) Φ₀ Ψ₀ Φ₁ Ψ₁)
    (withLpProdCongr_completedTensorProdEquiv_withLpProd_apply (hμ := hμ) (hν := hν) Φ₁ Ψ₀ Φ₀ Ψ₁)
    lpSectionExternalProductBlock_eq_arrowCongr hRA hRB hK hRK

/-- `HilbertBasis.lpSectionExternalProductBlockCokerEquiv` sends `([v] ⊗ y, x ⊗ [w])`, for
`x ∈ ker A`, `y ∈ ker B` and arbitrary sections `v` and `w`, to the class of the pair of pointwise
tensor products `(v ⊠ y, x ⊠ w)`. -/
@[simp]
theorem lpSectionExternalProductBlockCokerEquiv_apply_tmul (v : LpSection 𝕜 F₁ V₁ 2 μ) (y : B.ker)
    (x : A.ker) (w : LpSection 𝕜 F₁' W₁ 2 ν) :
    lpSectionExternalProductBlockCokerEquiv hA hAd hB hBd hb hc hAπ hBρ hRA hRB hK hRK
        (Submodule.Quotient.mk v ⊗ₜ y, x ⊗ₜ Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (WithLp.toLp 2
        (LpSection.prodTmul v (y : LpSection 𝕜 F₀' W₀ 2 ν),
          LpSection.prodTmul (x : LpSection 𝕜 F₀ V₀ 2 μ) w)) := by
  refine (externalProductBlockCokerEquiv_apply_tmul hA hAd hB hBd hb hc hAπ hBρ
    (Φ₀.isUnitary_lpSectionRepresentation hμ) (Φ₁.isUnitary_lpSectionRepresentation hμ)
    (Ψ₀.isUnitary_lpSectionRepresentation hν) (Ψ₁.isUnitary_lpSectionRepresentation hν) _ _
    (withLpProdCongr_completedTensorProdEquiv_withLpProd_apply (hμ := hμ) (hν := hν) Φ₀ Ψ₀ Φ₁ Ψ₁)
    (withLpProdCongr_completedTensorProdEquiv_withLpProd_apply (hμ := hμ) (hν := hν) Φ₁ Ψ₀ Φ₀ Ψ₁)
    lpSectionExternalProductBlock_eq_arrowCongr hRA hRB hK hRK v y x w).trans ?_
  simp

end HilbertBasis
