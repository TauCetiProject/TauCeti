/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.IsometricAction
public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.MeasureTheory.Function.LpSection.Action.HermitianSum
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.ExternalProduct

/-!
# The `L²` sections of an external tensor product as a representation of `G × H`

Let a group `G` act on `(M, μ)` preserving `μ`, and isometrically on a Hermitian vector bundle
`V → M` (`TauCeti.IsometricBundleAction`); let `H` act likewise on `(N, ν)` and `W → N`. Then
`G × H` acts on `M × N`, preserving `μ ⊗ ν`, and on `V ⊠ W`
(`TauCeti.IsometricBundleAction.externalTensor`), hence on `L²(V ⊠ W, μ ⊗ ν)`. This file shows that
the unitary

`L²(V, μ) ⊗̂ L²(W, ν) ≃ₗᵢ L²(V ⊠ W, μ ⊗ ν)`

of `TauCeti.LpSection.completedTensorProdEquiv` intertwines this representation with the external
tensor product `π ⊠̂ ρ` of the `L²`-section representations of `G` and `H`
(`TauCeti.IsometricBundleAction.lpSectionExternalTensorEquiv`). Consequently the representation of
`G × H` on `L²(V ⊠ W, μ ⊗ ν)` is strongly continuous when those of `G` and `H` are
(`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply`).

Through these equivalences, the external product block of equivariant operators
`A : L²(V₀) → L²(V₁)` and `B : L²(W₀) → L²(W₁)` becomes an operator between the `L²` sections of
external tensor products,

`D = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] :`
`L²(V₀ ⊠ W₀) ⊕ L²(V₁ ⊠ W₁) → L²(V₁ ⊠ W₀) ⊕ L²(V₀ ⊠ W₁)`

(`ContIntertwiningMap.lpSectionExternalProductBlock`), acting on pointwise tensors of sections as
the block matrix (`ContIntertwiningMap.lpSectionExternalProductBlock_apply_prodTmul`). When `A` and
`B` are Fredholm, so is `D`, and its equivariant index is the external product of theirs
(`ContIntertwiningMap.equivariantIndex_lpSectionExternalProductBlock`):

`ind_{G × H} D = ind_G A ⊠ ind_H B`.

This is the multiplicativity of the equivariant index for the product of a `G`-equivariant
operator on a bundle over `M` and an `H`-equivariant one on a bundle over `N`, acting on sections
of external tensor products over `M × N`.

The same block acts between the `L²` sections of the even and odd bundles
`V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁` and `V₁ ⊠ W₀ ⊕ V₀ ⊠ W₁`, the orthogonal direct sums of the external tensor
products (`TauCeti.HermitianSum`), on which `G × H` acts componentwise
(`TauCeti.IsometricBundleAction.hermitianSum`): reading the sections of a sum as pairs of sections
of the summands (`TauCeti.IsometricBundleAction.lpSectionHermitianSumEquiv`) gives
`ContIntertwiningMap.lpSectionHermitianSumExternalProductBlock`, with the same equivariant index
(`ContIntertwiningMap.equivariantIndex_lpSectionHermitianSumExternalProductBlock`). These are the
bundles on which the equivariant index of a classical pseudodifferential operator between them is
taken.

## Main definitions

* `TauCeti.IsometricBundleAction.lpSectionExternalTensorEquiv`: the equivalence of
  representations `π ⊠̂ ρ ≃ L²(V ⊠ W, μ ⊗ ν)`.
* `ContIntertwiningMap.lpSectionExternalProductBlock`: the external product block on `L²` sections
  of external tensor products.
* `ContIntertwiningMap.lpSectionHermitianSumExternalProductBlock`: the external product block
  between the `L²` sections of the even and odd Hermitian sums.

## Main results

* `TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply`: strong
  continuity of the representation of `G × H`.
* `TauCeti.IsometricBundleAction.withLpProdCongr_completedTensorProdEquiv_withLpProd_apply`: the
  unitaries on two summands `L²(Va) ⊗̂ L²(Wa)` and `L²(Vb) ⊗̂ L²(Wb)` are equivariant.
* `ContIntertwiningMap.equivariantIndex_lpSectionExternalProductBlock`: the equivariant index of
  the external product block is the external product of the equivariant indices.
* `ContIntertwiningMap.lpSectionHermitianSumExternalProductBlock_hermitianSumEquiv_symm_prodTmul`:
  the block between the Hermitian sums on pairs of pointwise tensors.
* `ContIntertwiningMap.equivariantIndex_lpSectionHermitianSumExternalProductBlock`: its equivariant
  index is the external product of the equivariant indices.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the product of a `G`-equivariant and an `H`-equivariant elliptic operator, acting on
  sections of external tensor products, and the multiplicativity of its index in `R(G × H)`).
-/

public section

noncomputable section

open Bundle MeasureTheory UniformSpace
open scoped TensorProduct TauCeti.IndependentProd ContRepresentation

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]
  {M N : Type*} [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M} {ν : Measure N}
  [SigmaFinite μ] [SigmaFinite ν]
  {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]
  [TopologicalSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [TopologicalSpace N] [OpensMeasurableSpace N] [SecondCountableTopology N]
  (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) (hν : ∀ h : H, MeasurePreserving (h • ·) ν ν)

namespace IsometricBundleAction

section Equiv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
  [∀ x, FiniteDimensional 𝕜 (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle 𝕜 F V] [ContinuousFiberNorm F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace 𝕜 (W y)]
  [∀ y, FiniteDimensional 𝕜 (W y)] [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W]
  [VectorBundle 𝕜 F' W] [ContinuousFiberNorm F' W]
  (Φ : IsometricBundleAction 𝕜 F V G) (Ψ : IsometricBundleAction 𝕜 F' W H)

/-- The pair `(g, h)` moves the pointwise tensor `s ⊗ t` of `L²` sections to the pointwise tensor
of the moved sections. -/
@[simp]
theorem lpSectionRepresentation_externalTensor_prodTmul (g : G × H)
    (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 F' W 2 ν) :
    (Φ.externalTensor Ψ).lpSectionRepresentation (IndependentProd.measurePreserving_smul hμ hν) 2
        g (LpSection.prodTmul s t) =
      LpSection.prodTmul (Φ.lpSectionRepresentation hμ 2 g.1 s)
        (Ψ.lpSectionRepresentation hν 2 g.2 t) := by
  refine LpSection.ext _ _ ?_
  filter_upwards [(Φ.externalTensor Ψ).coeFn_lpSectionRepresentation
      (IndependentProd.measurePreserving_smul hμ hν) g (LpSection.prodTmul s t),
    (IndependentProd.measurePreserving_smul hμ hν g⁻¹).quasiMeasurePreserving.ae
      (LpSection.coeFn_prodTmul s t),
    LpSection.coeFn_prodTmul (Φ.lpSectionRepresentation hμ 2 g.1 s)
      (Ψ.lpSectionRepresentation hν 2 g.2 t),
    Measure.quasiMeasurePreserving_fst.ae (Φ.coeFn_lpSectionRepresentation hμ g.1 s),
    Measure.quasiMeasurePreserving_snd.ae (Ψ.coeFn_lpSectionRepresentation hν g.2 t)]
    with p h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]
  exact externalTensor_apply_tmul Φ Ψ g p _ _

/-- **`L²` of an external tensor product as a representation of `G × H`.** The unitary
`L²(V, μ) ⊗̂ L²(W, ν) ≃ L²(V ⊠ W, μ ⊗ ν)` of `TauCeti.LpSection.completedTensorProdEquiv`
intertwines the external tensor product `π ⊠̂ ρ` of the `L²`-section representations of `G` and
`H` with the `L²`-section representation of `G × H` acting on `V ⊠ W`. -/
def lpSectionExternalTensorEquiv :
    ((Φ.lpSectionRepresentation hμ 2).externalTensorCompletion
        (Ψ.lpSectionRepresentation hν 2)).Equiv
      ((Φ.externalTensor Ψ).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμ hν) 2) :=
  .mk LpSection.completedTensorProdEquiv.toContinuousLinearEquiv fun g ↦ by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    induction u using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [ContinuousLinearMap.comp_apply] at hx hy ⊢
        rw [Completion.coe_add, map_add, map_add, hx, hy, map_add, map_add]
      | tmul s t =>
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContRepresentation.externalTensorCompletion_apply_coe_tmul,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          LpSection.completedTensorProdEquiv_coe_tmul]
        exact (lpSectionRepresentation_externalTensor_prodTmul hμ hν Φ Ψ g s t).symm

/-- The equivalence `π ⊠̂ ρ ≃ L²(V ⊠ W, μ ⊗ ν)` is `TauCeti.LpSection.completedTensorProdEquiv`. -/
@[simp]
theorem lpSectionExternalTensorEquiv_apply
    (u : Completion (LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 F' W 2 ν)) :
    lpSectionExternalTensorEquiv hμ hν Φ Ψ u = LpSection.completedTensorProdEquiv u :=
  (rfl)

/-- The inverse of the equivalence `π ⊠̂ ρ ≃ L²(V ⊠ W, μ ⊗ ν)` is the inverse of
`TauCeti.LpSection.completedTensorProdEquiv`. -/
@[simp]
theorem lpSectionExternalTensorEquiv_symm_apply
    (f : LpSection 𝕜 (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) 2 (μ.prod ν)) :
    (lpSectionExternalTensorEquiv hμ hν Φ Ψ).symm f = LpSection.completedTensorProdEquiv.symm f :=
  (rfl)

/-- **Strong continuity of the product representation.** If the `L²`-section representations of
`G` and `H` are strongly continuous, so is the `L²`-section representation of `G × H` acting on
`V ⊠ W`. -/
theorem continuous_lpSectionRepresentation_externalTensor_apply [TopologicalSpace G]
    [TopologicalSpace H] (hΦ : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμ 2 g f)
    (hΨ : ∀ f, Continuous fun h ↦ Ψ.lpSectionRepresentation hν 2 h f)
    (f : LpSection 𝕜 (ProjectiveTensor 𝕜 F F') (ExternalTensor 𝕜 V W) 2 (μ.prod ν)) :
    Continuous fun g ↦ (Φ.externalTensor Ψ).lpSectionRepresentation
      (IndependentProd.measurePreserving_smul hμ hν) 2 g f :=
  (lpSectionExternalTensorEquiv hμ hν Φ Ψ).continuous_apply
    (ContRepresentation.continuous_externalTensorCompletion_apply hΦ hΨ
      (Φ.isUnitary_lpSectionRepresentation hμ).exists_norm_le
      (Ψ.isUnitary_lpSectionRepresentation hν).exists_norm_le) f

end Equiv

section Transport

variable {Fa : Type*} [NormedAddCommGroup Fa] [NormedSpace 𝕜 Fa] [FiniteDimensional 𝕜 Fa]
  {Va : M → Type*} [∀ x, NormedAddCommGroup (Va x)] [∀ x, InnerProductSpace 𝕜 (Va x)]
  [∀ x, FiniteDimensional 𝕜 (Va x)] [TopologicalSpace (TotalSpace Fa Va)] [FiberBundle Fa Va]
  [VectorBundle 𝕜 Fa Va] [ContinuousFiberNorm Fa Va]
  {Fb : Type*} [NormedAddCommGroup Fb] [NormedSpace 𝕜 Fb] [FiniteDimensional 𝕜 Fb]
  {Vb : M → Type*} [∀ x, NormedAddCommGroup (Vb x)] [∀ x, InnerProductSpace 𝕜 (Vb x)]
  [∀ x, FiniteDimensional 𝕜 (Vb x)] [TopologicalSpace (TotalSpace Fb Vb)] [FiberBundle Fb Vb]
  [VectorBundle 𝕜 Fb Vb] [ContinuousFiberNorm Fb Vb]
  {Fa' : Type*} [NormedAddCommGroup Fa'] [NormedSpace 𝕜 Fa'] [FiniteDimensional 𝕜 Fa']
  {Wa : N → Type*} [∀ y, NormedAddCommGroup (Wa y)] [∀ y, InnerProductSpace 𝕜 (Wa y)]
  [∀ y, FiniteDimensional 𝕜 (Wa y)] [TopologicalSpace (TotalSpace Fa' Wa)] [FiberBundle Fa' Wa]
  [VectorBundle 𝕜 Fa' Wa] [ContinuousFiberNorm Fa' Wa]
  {Fb' : Type*} [NormedAddCommGroup Fb'] [NormedSpace 𝕜 Fb'] [FiniteDimensional 𝕜 Fb']
  {Wb : N → Type*} [∀ y, NormedAddCommGroup (Wb y)] [∀ y, InnerProductSpace 𝕜 (Wb y)]
  [∀ y, FiniteDimensional 𝕜 (Wb y)] [TopologicalSpace (TotalSpace Fb' Wb)] [FiberBundle Fb' Wb]
  [VectorBundle 𝕜 Fb' Wb] [ContinuousFiberNorm Fb' Wb]

/-- The unitaries `L²(V) ⊗̂ L²(W) ≃ L²(V ⊠ W)` on the two summands `L²(Va) ⊗̂ L²(Wa)` and
`L²(Vb) ⊗̂ L²(Wb)` carry the external tensor products of the representations to the representations
of `G × H`. -/
theorem withLpProdCongr_completedTensorProdEquiv_withLpProd_apply
    (Φa : IsometricBundleAction 𝕜 Fa Va G) (Ψa : IsometricBundleAction 𝕜 Fa' Wa H)
    (Φb : IsometricBundleAction 𝕜 Fb Vb G) (Ψb : IsometricBundleAction 𝕜 Fb' Wb H) (g : G × H)
    (x : WithLp 2 (Completion (LpSection 𝕜 Fa Va 2 μ ⊗[𝕜] LpSection 𝕜 Fa' Wa 2 ν) ×
      Completion (LpSection 𝕜 Fb Vb 2 μ ⊗[𝕜] LpSection 𝕜 Fb' Wb 2 ν))) :
    LinearIsometryEquiv.withLpProdCongr 2 LpSection.completedTensorProdEquiv
        LpSection.completedTensorProdEquiv
        ((((Φa.lpSectionRepresentation hμ 2).externalTensorCompletion
          (Ψa.lpSectionRepresentation hν 2)).withLpProd 2
          ((Φb.lpSectionRepresentation hμ 2).externalTensorCompletion
            (Ψb.lpSectionRepresentation hν 2))) g x) =
      (((Φa.externalTensor Ψa).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φb.externalTensor Ψb).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2)) g
        (LinearIsometryEquiv.withLpProdCongr 2 LpSection.completedTensorProdEquiv
          LpSection.completedTensorProdEquiv x) := by
  simpa using ((lpSectionExternalTensorEquiv hμ hν Φa Ψa).withLpProd 2
    (lpSectionExternalTensorEquiv hμ hν Φb Ψb)).toContIntertwiningMap.isIntertwining g x

end Transport

end IsometricBundleAction

end TauCeti

namespace ContIntertwiningMap

open TauCeti TauCeti.IsometricBundleAction ContRepresentation

variable {𝕜 : Type*} [RCLike 𝕜]
  {M N : Type*} [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M} {ν : Measure N}
  [SigmaFinite μ] [SigmaFinite ν] {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]
  [TopologicalSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [TopologicalSpace N] [OpensMeasurableSpace N] [SecondCountableTopology N]
  (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) (hν : ∀ h : H, MeasurePreserving (h • ·) ν ν)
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

/-- **The external product block on `L²` sections of external tensor products.** For equivariant
operators `A : L²(V₀, μ) → L²(V₁, μ)` and `B : L²(W₀, ν) → L²(W₁, ν)`, the operator

`D = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] :`
`L²(V₀ ⊠ W₀) ⊕ L²(V₁ ⊠ W₁) → L²(V₁ ⊠ W₀) ⊕ L²(V₀ ⊠ W₁)`

on the `L²` sections over `M × N` for `μ ⊗ ν`, intertwining the representations of `G × H`. It is
`ContIntertwiningMap.externalProductBlockCompletion` read through the identifications
`L²(V, μ) ⊗̂ L²(W, ν) ≃ L²(V ⊠ W, μ ⊗ ν)`; on pointwise tensors of sections it acts as the block
matrix (`ContIntertwiningMap.lpSectionExternalProductBlock_apply_prodTmul`). -/
def lpSectionExternalProductBlock
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2) :
    ((Φ₀.externalTensor Ψ₀).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₁.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2) →ⁱL
      ((Φ₁.externalTensor Ψ₀).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₀.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2) :=
  ((lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₀).withLpProd 2
      (lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₁)).toContIntertwiningMap.comp
    ((A.externalProductBlockCompletion B (Φ₀.isUnitary_lpSectionRepresentation hμ)
        (Φ₁.isUnitary_lpSectionRepresentation hμ) (Ψ₀.isUnitary_lpSectionRepresentation hν)
        (Ψ₁.isUnitary_lpSectionRepresentation hν)).comp
      ((lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₀).withLpProd 2
        (lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₁)).symm.toContIntertwiningMap)

/-- The external product block on `L²` sections is
`ContIntertwiningMap.externalProductBlockCompletion` composed on both sides with the equivalences
`L²(V, μ) ⊗̂ L²(W, ν) ≃ L²(V ⊠ W, μ ⊗ ν)`. -/
theorem lpSectionExternalProductBlock_def
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2) :
    A.lpSectionExternalProductBlock hμ hν B =
      ((lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₀).withLpProd 2
          (lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₁)).toContIntertwiningMap.comp
        ((A.externalProductBlockCompletion B (Φ₀.isUnitary_lpSectionRepresentation hμ)
            (Φ₁.isUnitary_lpSectionRepresentation hμ) (Ψ₀.isUnitary_lpSectionRepresentation hν)
            (Ψ₁.isUnitary_lpSectionRepresentation hν)).comp
          ((lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₀).withLpProd 2
            (lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₁)).symm.toContIntertwiningMap) :=
  (rfl)

/-- **The block matrix on pointwise tensors.** The external product block sends the pair of
pointwise tensors `(s₀ ⊗ t₀, s₁ ⊗ t₁)` to `(A s₀ ⊗ t₀ - s₁ ⊗ B† t₁, s₀ ⊗ B t₀ + A† s₁ ⊗ t₁)`. -/
@[simp]
theorem lpSectionExternalProductBlock_apply_prodTmul
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2)
    (s₀ : LpSection 𝕜 F₀ V₀ 2 μ) (t₀ : LpSection 𝕜 F₀' W₀ 2 ν) (s₁ : LpSection 𝕜 F₁ V₁ 2 μ)
    (t₁ : LpSection 𝕜 F₁' W₁ 2 ν) :
    A.lpSectionExternalProductBlock hμ hν B
        (WithLp.toLp 2 (LpSection.prodTmul s₀ t₀, LpSection.prodTmul s₁ t₁)) =
      WithLp.toLp 2
        (LpSection.prodTmul (A s₀) t₀ -
            LpSection.prodTmul s₁ (ContinuousLinearMap.adjoint B.toContinuousLinearMap t₁),
          LpSection.prodTmul s₀ (B t₀) +
            LpSection.prodTmul (ContinuousLinearMap.adjoint A.toContinuousLinearMap s₁) t₁) := by
  simp [lpSectionExternalProductBlock_def,
    ContinuousLinearMap.externalProductBlockCompletion_apply]

/-- **The external product block of Fredholm operators is Fredholm.** -/
theorem isFredholm_lpSectionExternalProductBlock
    {A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2}
    {B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2}
    (hA : A.toContinuousLinearMap.IsFredholm) (hB : B.toContinuousLinearMap.IsFredholm) :
    (A.lpSectionExternalProductBlock hμ hν B).toContinuousLinearMap.IsFredholm :=
  ((isFredholm_externalProductBlockCompletion hA hB (Φ₀.isUnitary_lpSectionRepresentation hμ)
      (Φ₁.isUnitary_lpSectionRepresentation hμ) (Ψ₀.isUnitary_lpSectionRepresentation hν)
      (Ψ₁.isUnitary_lpSectionRepresentation hν)).comp_equiv
      ((lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₀).withLpProd 2
        (lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₁)).symm.toContinuousLinearEquiv).equiv_comp
    ((lpSectionExternalTensorEquiv hμ hν Φ₁ Ψ₀).withLpProd 2
      (lpSectionExternalTensorEquiv hμ hν Φ₀ Ψ₁)).toContinuousLinearEquiv

/-- **The equivariant index on `L²` sections of external tensor products is multiplicative.** Let
`G` act on `(M, μ)` and isometrically on Hermitian bundles `V₀`, `V₁`, and `H` act on `(N, ν)`
and isometrically on Hermitian bundles `W₀`, `W₁`, with strongly continuous `L²`-section
representations. For equivariant Fredholm operators `A : L²(V₀) → L²(V₁)` and
`B : L²(W₀) → L²(W₁)`, the external product block
`D : L²(V₀ ⊠ W₀) ⊕ L²(V₁ ⊠ W₁) → L²(V₁ ⊠ W₀) ⊕ L²(V₀ ⊠ W₁)` has the equivariant index

`ind_{G × H} D = ind_G A ⊠ ind_H B`

in the representation ring of continuous finite-dimensional representations of `G × H`. -/
theorem equivariantIndex_lpSectionExternalProductBlock [TopologicalSpace G] [TopologicalSpace H]
    {A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2}
    {B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2}
    (hA : A.toContinuousLinearMap.IsFredholm) (hB : B.toContinuousLinearMap.IsFredholm)
    (hΦ₀ : ∀ f, Continuous fun g ↦ Φ₀.lpSectionRepresentation hμ 2 g f)
    (hΦ₁ : ∀ f, Continuous fun g ↦ Φ₁.lpSectionRepresentation hμ 2 g f)
    (hΨ₀ : ∀ f, Continuous fun h ↦ Ψ₀.lpSectionRepresentation hν 2 h f)
    (hΨ₁ : ∀ f, Continuous fun h ↦ Ψ₁.lpSectionRepresentation hν 2 h f) :
    (A.lpSectionExternalProductBlock hμ hν B).equivariantIndex
        (isFredholm_lpSectionExternalProductBlock hμ hν hA hB)
        (continuous_withLpProd_apply
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₀ hΦ₀ hΨ₀)
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₁ hΦ₁ hΨ₁))
        (continuous_withLpProd_apply
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₀ hΦ₁ hΨ₀)
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₁ hΦ₀ hΨ₁)) =
      contRepRingExternalTensor 𝕜 G H (A.equivariantIndex hA hΦ₀ hΦ₁)
        (B.equivariantIndex hB hΨ₀ hΨ₁) := by
  have hu₀ := Φ₀.isUnitary_lpSectionRepresentation hμ
  have hu₁ := Φ₁.isUnitary_lpSectionRepresentation hμ
  have hu₀' := Ψ₀.isUnitary_lpSectionRepresentation hν
  have hu₁' := Ψ₁.isUnitary_lpSectionRepresentation hν
  have hD := isFredholm_externalProductBlockCompletion hA hB hu₀ hu₁ hu₀' hu₁'
  have hc₀ := continuous_withLpProd_apply (p := 2)
    (continuous_externalTensorCompletion_apply hΦ₀ hΨ₀ hu₀.exists_norm_le hu₀'.exists_norm_le)
    (continuous_externalTensorCompletion_apply hΦ₁ hΨ₁ hu₁.exists_norm_le hu₁'.exists_norm_le)
  have hc₁ := continuous_withLpProd_apply (p := 2)
    (continuous_externalTensorCompletion_apply hΦ₁ hΨ₀ hu₁.exists_norm_le hu₀'.exists_norm_le)
    (continuous_externalTensorCompletion_apply hΦ₀ hΨ₁ hu₀.exists_norm_le hu₁'.exists_norm_le)
  -- Composing with the equivalences of representations on both sides does not change the index.
  rw [ContIntertwiningMap.equivariantIndex_congr (lpSectionExternalProductBlock_def hμ hν A B) _
      ((hD.comp_equiv _).equiv_comp _),
    ContIntertwiningMap.equivariantIndex_equiv_comp _ _ (hD.comp_equiv _) _ hc₁,
    ContIntertwiningMap.equivariantIndex_comp_equiv _ _ hD _ hc₀ hc₁]
  exact A.equivariantIndex_externalProductBlockCompletion B hA hB hu₀ hu₁ hu₀' hu₁' hΦ₀ hΦ₁ hΨ₀ hΨ₁

/-! ### The external product block between the even and odd Hermitian sums -/

/-- **The external product block between the even and odd Hermitian sums.** For equivariant
operators `A : L²(V₀, μ) → L²(V₁, μ)` and `B : L²(W₀, ν) → L²(W₁, ν)`, the operator

`D = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] : L²(V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁) → L²(V₁ ⊠ W₀ ⊕ V₀ ⊠ W₁)`

on the `L²` sections over `M × N` of the orthogonal direct sums of external tensor products
(`TauCeti.HermitianSum`), intertwining the representations of `G × H` acting componentwise on the
sums (`TauCeti.IsometricBundleAction.hermitianSum`). It is
`ContIntertwiningMap.lpSectionExternalProductBlock` read through the identifications
`L²(E ⊕ E') ≃ L²(E) ⊕₂ L²(E')` (`TauCeti.IsometricBundleAction.lpSectionHermitianSumEquiv`). -/
def lpSectionHermitianSumExternalProductBlock
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2) :
    ((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁)).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμ hν) 2 →ⁱL
      ((Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁)).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμ hν) 2 :=
  (lpSectionHermitianSumEquiv _ _ _).symm.toContIntertwiningMap.comp
    ((A.lpSectionExternalProductBlock hμ hν B).comp
      (lpSectionHermitianSumEquiv _ _ _).toContIntertwiningMap)

/-- The external product block between the Hermitian sums is
`ContIntertwiningMap.lpSectionExternalProductBlock` composed on both sides with the equivalences
`L²(E ⊕ E') ≃ L²(E) ⊕₂ L²(E')`. -/
theorem lpSectionHermitianSumExternalProductBlock_def
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2) :
    A.lpSectionHermitianSumExternalProductBlock hμ hν B =
      (lpSectionHermitianSumEquiv _ _ _).symm.toContIntertwiningMap.comp
        ((A.lpSectionExternalProductBlock hμ hν B).comp
          (lpSectionHermitianSumEquiv _ _ _).toContIntertwiningMap) :=
  (rfl)

/-- The external product block between the Hermitian sums is the external product block on the
pairs of components of an `L²` section: `TauCeti.LpSection.hermitianSumEquiv` carries one to the
other. -/
@[simp]
theorem hermitianSumEquiv_lpSectionHermitianSumExternalProductBlock
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2)
    (f : LpSection 𝕜 ((ProjectiveTensor 𝕜 F₀ F₀') × ProjectiveTensor 𝕜 F₁ F₁')
      (HermitianSum 𝕜 (ExternalTensor 𝕜 V₀ W₀) (ExternalTensor 𝕜 V₁ W₁)) 2 (μ.prod ν)) :
    LpSection.hermitianSumEquiv (A.lpSectionHermitianSumExternalProductBlock hμ hν B f) =
      A.lpSectionExternalProductBlock hμ hν B (LpSection.hermitianSumEquiv f) := by
  simp [lpSectionHermitianSumExternalProductBlock_def]

/-- **The block matrix on pointwise tensors.** The external product block between the Hermitian
sums sends the section `(s₀ ⊗ t₀, s₁ ⊗ t₁)` of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁`, formed by two pointwise tensors,
to the section `(A s₀ ⊗ t₀ - s₁ ⊗ B† t₁, s₀ ⊗ B t₀ + A† s₁ ⊗ t₁)` of `V₁ ⊠ W₀ ⊕ V₀ ⊠ W₁`. -/
@[simp]
theorem lpSectionHermitianSumExternalProductBlock_hermitianSumEquiv_symm_prodTmul
    (A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2)
    (B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2)
    (s₀ : LpSection 𝕜 F₀ V₀ 2 μ) (t₀ : LpSection 𝕜 F₀' W₀ 2 ν) (s₁ : LpSection 𝕜 F₁ V₁ 2 μ)
    (t₁ : LpSection 𝕜 F₁' W₁ 2 ν) :
    A.lpSectionHermitianSumExternalProductBlock hμ hν B (LpSection.hermitianSumEquiv.symm
        (WithLp.toLp 2 (LpSection.prodTmul s₀ t₀, LpSection.prodTmul s₁ t₁))) =
      LpSection.hermitianSumEquiv.symm (WithLp.toLp 2
        (LpSection.prodTmul (A s₀) t₀ -
            LpSection.prodTmul s₁ (ContinuousLinearMap.adjoint B.toContinuousLinearMap t₁),
          LpSection.prodTmul s₀ (B t₀) +
            LpSection.prodTmul (ContinuousLinearMap.adjoint A.toContinuousLinearMap s₁) t₁)) :=
  LpSection.hermitianSumEquiv.injective (by simp)

/-- **The external product block between the Hermitian sums of Fredholm operators is
Fredholm.** -/
theorem isFredholm_lpSectionHermitianSumExternalProductBlock
    {A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2}
    {B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2}
    (hA : A.toContinuousLinearMap.IsFredholm) (hB : B.toContinuousLinearMap.IsFredholm) :
    (A.lpSectionHermitianSumExternalProductBlock hμ hν B).toContinuousLinearMap.IsFredholm :=
  ((isFredholm_lpSectionExternalProductBlock hμ hν hA hB).comp_equiv
      (lpSectionHermitianSumEquiv _ _ _).toContinuousLinearEquiv).equiv_comp
    (lpSectionHermitianSumEquiv _ _ _).symm.toContinuousLinearEquiv

/-- **The equivariant index between the even and odd Hermitian sums is multiplicative.** Let `G`
act on `(M, μ)` and isometrically on Hermitian bundles `V₀`, `V₁`, and `H` act on `(N, ν)` and
isometrically on Hermitian bundles `W₀`, `W₁`, with strongly continuous `L²`-section
representations. For equivariant Fredholm operators `A : L²(V₀) → L²(V₁)` and
`B : L²(W₀) → L²(W₁)`, the external product block
`D : L²(V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁) → L²(V₁ ⊠ W₀ ⊕ V₀ ⊠ W₁)` between the orthogonal direct sums, with
`G × H` acting componentwise on them, has the equivariant index

`ind_{G × H} D = ind_G A ⊠ ind_H B`. -/
theorem equivariantIndex_lpSectionHermitianSumExternalProductBlock [TopologicalSpace G]
    [TopologicalSpace H]
    {A : Φ₀.lpSectionRepresentation hμ 2 →ⁱL Φ₁.lpSectionRepresentation hμ 2}
    {B : Ψ₀.lpSectionRepresentation hν 2 →ⁱL Ψ₁.lpSectionRepresentation hν 2}
    (hA : A.toContinuousLinearMap.IsFredholm) (hB : B.toContinuousLinearMap.IsFredholm)
    (hΦ₀ : ∀ f, Continuous fun g ↦ Φ₀.lpSectionRepresentation hμ 2 g f)
    (hΦ₁ : ∀ f, Continuous fun g ↦ Φ₁.lpSectionRepresentation hμ 2 g f)
    (hΨ₀ : ∀ f, Continuous fun h ↦ Ψ₀.lpSectionRepresentation hν 2 h f)
    (hΨ₁ : ∀ f, Continuous fun h ↦ Ψ₁.lpSectionRepresentation hν 2 h f) :
    (A.lpSectionHermitianSumExternalProductBlock hμ hν B).equivariantIndex
        (isFredholm_lpSectionHermitianSumExternalProductBlock hμ hν hA hB)
        (continuous_lpSectionRepresentation_hermitianSum_apply _ _ _
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₀ hΦ₀ hΨ₀)
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₁ hΦ₁ hΨ₁))
        (continuous_lpSectionRepresentation_hermitianSum_apply _ _ _
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₀ hΦ₁ hΨ₀)
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₁ hΦ₀ hΨ₁)) =
      contRepRingExternalTensor 𝕜 G H (A.equivariantIndex hA hΦ₀ hΦ₁)
        (B.equivariantIndex hB hΨ₀ hΨ₁) := by
  have hD := isFredholm_lpSectionExternalProductBlock hμ hν hA hB
  have hc₀ := continuous_withLpProd_apply (p := 2)
    (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₀ hΦ₀ hΨ₀)
    (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₁ hΦ₁ hΨ₁)
  have hc₁ := continuous_withLpProd_apply (p := 2)
    (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₀ hΦ₁ hΨ₀)
    (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₁ hΦ₀ hΨ₁)
  -- Composing with the equivalences of representations on both sides does not change the index.
  rw [ContIntertwiningMap.equivariantIndex_congr
      (lpSectionHermitianSumExternalProductBlock_def hμ hν A B) _
      ((hD.comp_equiv _).equiv_comp _),
    ContIntertwiningMap.equivariantIndex_equiv_comp _ _ (hD.comp_equiv _) _ hc₁,
    ContIntertwiningMap.equivariantIndex_comp_equiv _ _ hD _ hc₀ hc₁]
  exact A.equivariantIndex_lpSectionExternalProductBlock hμ hν hA hB hΦ₀ hΦ₁ hΨ₀ hΨ₁

end ContIntertwiningMap
