/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Action.ExternalTensor
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.GradedTensorSum
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GradedTensorSum

/-!
# The equivariant index of the external product block on `L²` sections

Let a group `G` act isometrically on Hermitian bundles `V₀, V₁ → M`, preserving a measure `μ`, and
a group `H` act likewise on `W₀, W₁ → N`, preserving `ν`. Let `A : L²(V₀) → L²(V₁)` and
`B : L²(W₀) → L²(W₁)` be closed densely defined operators commuting with the `L²`-section
representations, whose Hermitian dilations `D_A` and `D_B` have Hilbert bases of eigenvectors. The
even-to-odd block of the graded tensor sum `D = D_A ⊗ 1 + Γ ⊗ D_B`, read on the `L²` sections of
the external tensor products over `M × N`, is the operator

`K = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] : L²(V₀ ⊠ W₀) ⊕ L²(V₁ ⊠ W₁) → L²(V₁ ⊠ W₀) ⊕ L²(V₀ ⊠ W₁)`

(`HilbertBasis.lpSectionExternalProductBlock`). This file shows that `K` commutes with the actions
of `G × H` on these sections (`HilbertBasis.isEquivariant_lpSectionExternalProductBlock`), and that
when `D` is Fredholm on its graph space, `K`, as an intertwining map on its graph space, has the
equivariant index of the even-to-odd part `D⁺` of `D`
(`HilbertBasis.equivariantIndex_graphSndIntertwiningMap_lpSectionExternalProductBlock`):

`ind_{G × H} K = ind_{G × H} D⁺`,

which is `ind_G A ⊠ ind_H B`
(`HilbertBasis.equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation`).
`K` is Fredholm on its graph space when `D` is
(`HilbertBasis.isFredholm_graphSnd_lpSectionExternalProductBlock`). Both statements are those of
`HilbertBasis.isEquivariant_arrowCongr_externalProductBlock` and
`HilbertBasis.equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr_externalProductBlock`, for
the
unitaries `L²(V) ⊗̂ L²(W) ≃ L²(V ⊠ W)` (`TauCeti.LpSection.completedTensorProdEquiv`), which carry
the external tensor products of the representations to the representations of `G × H`
(`TauCeti.IsometricBundleAction.lpSectionExternalTensorEquiv`).

These are the operator and the representations on which the equivariant index of a classical
operator between the even and odd bundles over `M × N` is taken, so this is the form in which the
even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` is compared with classical approximations.

## Main results

* `TauCeti.IsometricBundleAction.withLpProdCongr_completedTensorProdEquiv_withLpProd_apply`:
  the unitaries onto the `L²` sections of the even and odd bundles are equivariant.
* `HilbertBasis.isEquivariant_lpSectionExternalProductBlock`: `K` commutes with the actions of
  `G × H`.
* `HilbertBasis.equivariantIndex_graphSndIntertwiningMap_lpSectionExternalProductBlock`:
  `ind_{G × H} K = ind_{G × H} D⁺`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the product of a `G`-equivariant and an `H`-equivariant elliptic operator, acting on
  the sections of external tensor products, and the multiplicativity of its index in `R(G × H)`).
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
theorem
    _root_.TauCeti.IsometricBundleAction.withLpProdCongr_completedTensorProdEquiv_withLpProd_apply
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

include hA hAd hB hBd hb hc hAπ hBρ in
/-- **The external product block on `L²` sections is equivariant.** For closed densely defined
`A : L²(V₀) → L²(V₁)` and `B : L²(W₀) → L²(W₁)` commuting with the `L²`-section representations of
`G` and `H`, whose Hermitian dilations have Hilbert bases of eigenvectors, the external product
block

`K = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] : L²(V₀ ⊠ W₀) ⊕ L²(V₁ ⊠ W₁) → L²(V₁ ⊠ W₀) ⊕ L²(V₀ ⊠ W₁)`

commutes with the actions of `G × H` on the `L²` sections over `M × N`. -/
theorem isEquivariant_lpSectionExternalProductBlock :
    (b.lpSectionExternalProductBlock c lam mu).IsEquivariant
      (((Φ₀.externalTensor Ψ₀).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₁.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2))
      (((Φ₁.externalTensor Ψ₀).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₀.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2)) := by
  rw [lpSectionExternalProductBlock_eq_arrowCongr]
  exact isEquivariant_arrowCongr_externalProductBlock hA hAd hB hBd hb hc hAπ hBρ
    (Φ₀.isUnitary_lpSectionRepresentation hμ) (Φ₁.isUnitary_lpSectionRepresentation hμ)
    (Ψ₀.isUnitary_lpSectionRepresentation hν) (Ψ₁.isUnitary_lpSectionRepresentation hν) _ _
    (withLpProdCongr_completedTensorProdEquiv_withLpProd_apply Φ₀ Ψ₀ Φ₁ Ψ₁)
    (withLpProdCongr_completedTensorProdEquiv_withLpProd_apply Φ₁ Ψ₀ Φ₀ Ψ₁)

include hA hAd hB hBd hb hc hAπ hBρ in
/-- **The external product block on `L²` sections has the equivariant index of `D⁺`.** Under the
hypotheses of `HilbertBasis.isEquivariant_lpSectionExternalProductBlock`, let the representations
of `G` and `H` on the `L²` sections be strongly continuous and the graded tensor sum
`D = D_A ⊗ 1 + Γ ⊗ D_B` be Fredholm on its graph space. Then the external product block `K`, an
intertwining map on its graph space for the actions of `G × H` on the `L²` sections over `M × N`,
has the equivariant index of the even-to-odd part `D⁺` of `D`
(`LinearPMap.evenToOddEquivariantIndex`). The equivariance `hK` and the Fredholm property `hKF` of
`K` are hypotheses, supplied by `HilbertBasis.isEquivariant_lpSectionExternalProductBlock` and by
`HilbertBasis.isFredholm_graphSnd_lpSectionExternalProductBlock` (through
`LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap`); any proofs give the same index. -/
theorem equivariantIndex_graphSndIntertwiningMap_lpSectionExternalProductBlock
    [TopologicalSpace G] [TopologicalSpace H]
    (hF : (b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₀ V₀ 2 μ)).withLpProdMap 2
        (-ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F₁ V₁ 2 μ)))).graphSnd.IsFredholm)
    (hΦ₀ : ∀ f, Continuous fun g ↦ Φ₀.lpSectionRepresentation hμ 2 g f)
    (hΦ₁ : ∀ f, Continuous fun g ↦ Φ₁.lpSectionRepresentation hμ 2 g f)
    (hΨ₀ : ∀ f, Continuous fun h ↦ Ψ₀.lpSectionRepresentation hν 2 h f)
    (hΨ₁ : ∀ f, Continuous fun h ↦ Ψ₁.lpSectionRepresentation hν 2 h f)
    (hK : (b.lpSectionExternalProductBlock c lam mu).IsEquivariant
      (((Φ₀.externalTensor Ψ₀).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₁.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2))
      (((Φ₁.externalTensor Ψ₀).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2).withLpProd 2
        ((Φ₀.externalTensor Ψ₁).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμ hν) 2)))
    (hKF : (graphSndIntertwiningMap hK).toContinuousLinearMap.IsFredholm) :
    (graphSndIntertwiningMap hK).equivariantIndex hKF
        (continuous_graphSpaceRepresentation_apply hK
          (continuous_withLpProd_apply
            (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₀ hΦ₀ hΨ₀)
            (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₁ hΦ₁ hΨ₁))
          (continuous_withLpProd_apply
            (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₀ hΦ₁ hΨ₀)
            (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₁ hΦ₀ hΨ₁)))
        (continuous_withLpProd_apply
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₀ hΦ₁ hΨ₀)
          (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₁ hΦ₀ hΨ₁)) =
      evenToOddEquivariantIndex
        (fun _ _ ↦ mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation hAd hBd hb hc)
        (isEquivariant_gradedTensorSum_of_hermitianDilation hA hAd hB hBd hb hc hAπ hBρ
          (Φ₀.isUnitary_lpSectionRepresentation hμ) (Φ₁.isUnitary_lpSectionRepresentation hμ)
          (Ψ₀.isUnitary_lpSectionRepresentation hν) (Ψ₁.isUnitary_lpSectionRepresentation hν))
        (commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion _ _ _ _)
        (ContinuousLinearMap.involutive_of_mul_self_eq_one
          (TensorProduct.mapLCompletion_mul_self_eq_one
            ContinuousLinearMap.withLpProdMap_id_neg_mul_self
            ContinuousLinearMap.withLpProdMap_id_neg_mul_self)) hF
        (continuous_externalTensorCompletion_withLpProd_apply hΦ₀ hΦ₁ hΨ₀ hΨ₁
          (Φ₀.isUnitary_lpSectionRepresentation hμ) (Φ₁.isUnitary_lpSectionRepresentation hμ)
          (Ψ₀.isUnitary_lpSectionRepresentation hν) (Ψ₁.isUnitary_lpSectionRepresentation hν)) := by
  -- Matching the conclusion with the goal first fixes the implicit arguments by unification, and
  -- `simpa` then reads the intertwining hypotheses in the instances of the goal; elaborating the
  -- hypotheses first unifies differently found instances by unfolding, which is far slower.
  apply equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr_externalProductBlock
  case hKeq => exact lpSectionExternalProductBlock_eq_arrowCongr
  case hU =>
    exact fun g x ↦ by
      simpa using withLpProdCongr_completedTensorProdEquiv_withLpProd_apply Φ₀ Ψ₀ Φ₁ Ψ₁ g x
  case hU' =>
    exact fun g x ↦ by
      simpa using withLpProdCongr_completedTensorProdEquiv_withLpProd_apply Φ₁ Ψ₀ Φ₀ Ψ₁ g x
  case hπ₀u => exact Φ₀.isUnitary_lpSectionRepresentation hμ
  case hπ₁u => exact Φ₁.isUnitary_lpSectionRepresentation hμ
  case hρ₀u => exact Ψ₀.isUnitary_lpSectionRepresentation hν
  case hρ₁u => exact Ψ₁.isUnitary_lpSectionRepresentation hν
  case hσ =>
    exact continuous_withLpProd_apply
      (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₀ Ψ₀ hΦ₀ hΨ₀)
      (continuous_lpSectionRepresentation_externalTensor_apply hμ hν Φ₁ Ψ₁ hΦ₁ hΨ₁)
  all_goals assumption

end HilbertBasis
