/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Action.HermitianSum
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.ArrowCongr

/-!
# Equivariant operators between `L²` sections of orthogonal direct sums

Let a group `G` act on `M`, preserving a measure `μ`, and on Hermitian bundles `E₁`, `E₂`, `F₁` and
`F₂` over `M` by fibrewise linear isometries. A partial operator
`K : L²(E₁, μ) ⊕ L²(E₂, μ) → L²(F₁, μ) ⊕ L²(F₂, μ)` is, through the unitaries
`L²(E₁ ⊕ E₂, μ) ≃ L²(E₁, μ) ⊕ L²(E₂, μ)` (`TauCeti.LpSection.hermitianSumEquiv`), a partial operator
from `L²(E₁ ⊕ E₂, μ)` to `L²(F₁ ⊕ F₂, μ)`. These unitaries are equivalences of representations
(`TauCeti.IsometricBundleAction.lpSectionHermitianSumEquiv`), so the operator between the sections
of the orthogonal sums is equivariant when `K` is, and has the equivariant index of `K` when `K` is
Fredholm on its graph space.

Block operators between direct sums of spaces of `L²` sections, such as the external product block
`HilbertBasis.lpSectionExternalProductBlock` of two operators, are compared in this way with
operators between the sections of bundles, such as pseudodifferential operators.

## Main results

* `TauCeti.IsometricBundleAction.isEquivariant_arrowCongr_hermitianSumEquiv_symm`: the operator
  between the sections of the orthogonal sums is equivariant.
* `TauCeti.IsometricBundleAction.equivariantIndex_eq_of_eq_arrowCongr_hermitianSumEquiv_symm`: it
  has the same equivariant index.
-/

public section

noncomputable section

open Bundle MeasureTheory

namespace TauCeti

namespace IsometricBundleAction

variable {𝕜 M : Type*} [RCLike 𝕜] [TopologicalSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M] [SecondCountableTopology M] {μ : Measure M}
  {G : Type*} [Group G] [MulAction G M] {hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ}
  {V₁ V₂ W₁ W₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂]
  [NormedSpace 𝕜 V₂] [NormedAddCommGroup W₁] [NormedSpace 𝕜 W₁] [NormedAddCommGroup W₂]
  [NormedSpace 𝕜 W₂] {E₁ E₂ F₁ F₂ : M → Type*}
  [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace 𝕜 (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle 𝕜 V₁ E₁]
  [ContinuousFiberNorm V₁ E₁]
  [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace 𝕜 (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle 𝕜 V₂ E₂]
  [ContinuousFiberNorm V₂ E₂]
  [TopologicalSpace (TotalSpace W₁ F₁)] [∀ x, NormedAddCommGroup (F₁ x)]
  [∀ x, InnerProductSpace 𝕜 (F₁ x)] [FiberBundle W₁ F₁] [VectorBundle 𝕜 W₁ F₁]
  [ContinuousFiberNorm W₁ F₁]
  [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace 𝕜 (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle 𝕜 W₂ F₂]
  [ContinuousFiberNorm W₂ F₂]
  {Φ₁ : IsometricBundleAction 𝕜 V₁ E₁ G} {Φ₂ : IsometricBundleAction 𝕜 V₂ E₂ G}
  {Ψ₁ : IsometricBundleAction 𝕜 W₁ F₁ G} {Ψ₂ : IsometricBundleAction 𝕜 W₂ F₂ G}
  {K : WithLp 2 (LpSection 𝕜 V₁ E₁ 2 μ × LpSection 𝕜 V₂ E₂ 2 μ) →ₗ.[𝕜]
    WithLp 2 (LpSection 𝕜 W₁ F₁ 2 μ × LpSection 𝕜 W₂ F₂ 2 μ)}

/-- The transport through the unitaries `TauCeti.LpSection.hermitianSumEquiv` is the one through the
equivalences of representations `TauCeti.IsometricBundleAction.lpSectionHermitianSumEquiv`. -/
private theorem arrowCongr_hermitianSumEquiv_symm_eq :
    K.arrowCongr LpSection.hermitianSumEquiv.toLinearEquiv.symm
        LpSection.hermitianSumEquiv.toLinearEquiv.symm =
      K.arrowCongr
        ((lpSectionHermitianSumEquiv hμ Φ₁ Φ₂).symm.toContinuousLinearEquiv : _ ≃ₗ[𝕜] _)
        ((lpSectionHermitianSumEquiv hμ Ψ₁ Ψ₂).symm.toContinuousLinearEquiv : _ ≃ₗ[𝕜] _) :=
  congrArg₂ _ (LinearEquiv.ext fun x ↦ (lpSectionHermitianSumEquiv_symm_apply hμ Φ₁ Φ₂ x).symm)
    (LinearEquiv.ext fun x ↦ (lpSectionHermitianSumEquiv_symm_apply hμ Ψ₁ Ψ₂ x).symm)

/-- **Equivariant operators between `L²` sections of orthogonal sums.** If a partial operator `K`
from `L²(E₁, μ) ⊕ L²(E₂, μ)` to `L²(F₁, μ) ⊕ L²(F₂, μ)` commutes with the direct sums of the
representations of `G`, then the operator from `L²(E₁ ⊕ E₂, μ)` to `L²(F₁ ⊕ F₂, μ)` which it is
through `TauCeti.LpSection.hermitianSumEquiv` commutes with the representations of the
componentwise actions. -/
theorem isEquivariant_arrowCongr_hermitianSumEquiv_symm
    (hK : K.IsEquivariant
      ((Φ₁.lpSectionRepresentation hμ 2).withLpProd 2 (Φ₂.lpSectionRepresentation hμ 2))
      ((Ψ₁.lpSectionRepresentation hμ 2).withLpProd 2 (Ψ₂.lpSectionRepresentation hμ 2))) :
    (K.arrowCongr LpSection.hermitianSumEquiv.toLinearEquiv.symm
        LpSection.hermitianSumEquiv.toLinearEquiv.symm).IsEquivariant
      ((Φ₁.hermitianSum Φ₂).lpSectionRepresentation hμ 2)
      ((Ψ₁.hermitianSum Ψ₂).lpSectionRepresentation hμ 2) := by
  rw [arrowCongr_hermitianSumEquiv_symm_eq (hμ := hμ) (Φ₁ := Φ₁) (Φ₂ := Φ₂) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)]
  exact hK.arrowCongr _ _

/-- **The equivariant index between `L²` sections of orthogonal sums.** Let `K` from
`L²(E₁, μ) ⊕ L²(E₂, μ)` to `L²(F₁, μ) ⊕ L²(F₂, μ)` commute with the strongly continuous
representations of `G` and be Fredholm on its graph space. The operator `f` from `L²(E₁ ⊕ E₂, μ)` to
`L²(F₁ ⊕ F₂, μ)` which it is through `TauCeti.LpSection.hermitianSumEquiv` has the equivariant index
of `K`. The equivariance `hf` and the Fredholm property `hF` of `f` follow from those of `K`, by
`TauCeti.IsometricBundleAction.isEquivariant_arrowCongr_hermitianSumEquiv_symm` and
`LinearPMap.isFredholm_graphSnd_arrowCongr_iff`; any proofs give the same index. -/
theorem equivariantIndex_eq_of_eq_arrowCongr_hermitianSumEquiv_symm [TopologicalSpace G]
    (hK : K.IsEquivariant
      ((Φ₁.lpSectionRepresentation hμ 2).withLpProd 2 (Φ₂.lpSectionRepresentation hμ 2))
      ((Ψ₁.lpSectionRepresentation hμ 2).withLpProd 2 (Ψ₂.lpSectionRepresentation hμ 2)))
    (hKF : (LinearPMap.graphSndIntertwiningMap hK).toContinuousLinearMap.IsFredholm)
    (hΦ₁ : ∀ f, Continuous fun g ↦ Φ₁.lpSectionRepresentation hμ 2 g f)
    (hΦ₂ : ∀ f, Continuous fun g ↦ Φ₂.lpSectionRepresentation hμ 2 g f)
    (hΨ₁ : ∀ f, Continuous fun g ↦ Ψ₁.lpSectionRepresentation hμ 2 g f)
    (hΨ₂ : ∀ f, Continuous fun g ↦ Ψ₂.lpSectionRepresentation hμ 2 g f)
    {f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ →ₗ.[𝕜]
      LpSection 𝕜 (W₁ × W₂) (HermitianSum 𝕜 F₁ F₂) 2 μ}
    (hfK : f = K.arrowCongr LpSection.hermitianSumEquiv.toLinearEquiv.symm
      LpSection.hermitianSumEquiv.toLinearEquiv.symm)
    (hf : f.IsEquivariant ((Φ₁.hermitianSum Φ₂).lpSectionRepresentation hμ 2)
      ((Ψ₁.hermitianSum Ψ₂).lpSectionRepresentation hμ 2))
    (hF : (LinearPMap.graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm) :
    (LinearPMap.graphSndIntertwiningMap hf).equivariantIndex hF
        (LinearPMap.continuous_graphSpaceRepresentation_apply hf
          (continuous_lpSectionRepresentation_hermitianSum_apply hμ Φ₁ Φ₂ hΦ₁ hΦ₂)
          (continuous_lpSectionRepresentation_hermitianSum_apply hμ Ψ₁ Ψ₂ hΨ₁ hΨ₂))
        (continuous_lpSectionRepresentation_hermitianSum_apply hμ Ψ₁ Ψ₂ hΨ₁ hΨ₂) =
      (LinearPMap.graphSndIntertwiningMap hK).equivariantIndex hKF
        (LinearPMap.continuous_graphSpaceRepresentation_apply hK
          (ContRepresentation.continuous_withLpProd_apply hΦ₁ hΦ₂)
          (ContRepresentation.continuous_withLpProd_apply hΨ₁ hΨ₂))
        (ContRepresentation.continuous_withLpProd_apply hΨ₁ hΨ₂) :=
  LinearPMap.equivariantIndex_graphSndIntertwiningMap_of_eq_arrowCongr
    (lpSectionHermitianSumEquiv hμ Φ₁ Φ₂).symm (lpSectionHermitianSumEquiv hμ Ψ₁ Ψ₂).symm
    (hfK.trans arrowCongr_hermitianSumEquiv_symm_eq) hK hKF hf hF
    (ContRepresentation.continuous_withLpProd_apply hΦ₁ hΦ₂)
    (ContRepresentation.continuous_withLpProd_apply hΨ₁ hΨ₂)
    (continuous_lpSectionRepresentation_hermitianSum_apply hμ Φ₁ Φ₂ hΦ₁ hΦ₂)
    (continuous_lpSectionRepresentation_hermitianSum_apply hμ Ψ₁ Ψ₂ hΨ₁ hΨ₂)

end IsometricBundleAction

end TauCeti
