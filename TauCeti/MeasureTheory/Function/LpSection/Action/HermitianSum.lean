/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.MeasureTheory.Function.LpSection.HermitianSum
public import TauCeti.RepresentationTheory.Continuous.WithLpProd
public import TauCeti.Topology.VectorBundle.IsometricAction.HermitianSum

/-!
# The `L²` sections of an orthogonal direct sum as a representation

Let a group `G` act on `(M, μ)` preserving `μ`, and on Hermitian vector bundles `E₁`, `E₂` over `M`
by fibrewise linear isometries `Φ₁`, `Φ₂`. Then `G` acts componentwise on their orthogonal direct
sum `TauCeti.HermitianSum 𝕜 E₁ E₂` (`TauCeti.IsometricBundleAction.hermitianSum`), hence on its
`L²` sections. This file shows that the unitary

`L²(E₁ ⊕ E₂, μ) ≃ₗᵢ L²(E₁, μ) ⊕₂ L²(E₂, μ)`

of `TauCeti.LpSection.hermitianSumEquiv` intertwines this representation with the direct sum
`π₁ ⊕ π₂` of the `L²`-section representations of `Φ₁` and `Φ₂`
(`TauCeti.IsometricBundleAction.lpSectionHermitianSumEquiv`). Consequently the representation on
`L²(E₁ ⊕ E₂, μ)` is strongly continuous when those on `L²(E₁, μ)` and `L²(E₂, μ)` are
(`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_hermitianSum_apply`).

Operators between orthogonal direct sums of bundles, such as the classical pseudodifferential
operators between the even and odd bundles `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` of a
product of two equivariant elliptic operators, have their equivariant index computed with the
representation on the `L²` sections of the sum. The Hilbert-space constructions of the product,
such as its external product block, act on the direct sums of the spaces of `L²` sections of the
summands. This equivalence moves intertwining maps between the two descriptions.

## Main definitions

* `TauCeti.IsometricBundleAction.lpSectionHermitianSumEquiv`: the equivalence of representations
  `L²(E₁ ⊕ E₂, μ) ≃ π₁ ⊕ π₂`.

## Main results

* `TauCeti.IsometricBundleAction.hermitianSumEquiv_lpSectionRepresentation_hermitianSum`: the
  unitary intertwines the two actions.
* `TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_hermitianSum_apply`: strong
  continuity of the representation on `L²(E₁ ⊕ E₂, μ)`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §2
  and §6 (the action of a compact group on the sections of an equivariant bundle).
-/

public section

noncomputable section

open Bundle MeasureTheory

namespace TauCeti

namespace IsometricBundleAction

variable {𝕜 M : Type*} [RCLike 𝕜] [TopologicalSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M] [SecondCountableTopology M] {μ : Measure M}
  {G : Type*} [Group G] [MulAction G M] (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂]
  [NormedSpace 𝕜 F₂] {E₁ E₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace 𝕜 (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace 𝕜 (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [ContinuousFiberNorm F₁ E₁] [ContinuousFiberNorm F₂ E₂]
  (Φ₁ : IsometricBundleAction 𝕜 F₁ E₁ G) (Φ₂ : IsometricBundleAction 𝕜 F₂ E₂ G)

/-- **The unitary `L²(E₁ ⊕ E₂) ≃ L²(E₁) ⊕₂ L²(E₂)` is equivariant.** Moving an `L²` section of the
orthogonal sum by the componentwise action and then taking its two components is taking the
components and then moving each by the action on its summand. -/
theorem hermitianSumEquiv_lpSectionRepresentation_hermitianSum (g : G)
    (f : LpSection 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    LpSection.hermitianSumEquiv ((Φ₁.hermitianSum Φ₂).lpSectionRepresentation hμ 2 g f) =
      WithLp.toLp 2 (Φ₁.lpSectionRepresentation hμ 2 g (LpSection.hermitianSumEquiv f).fst,
        Φ₂.lpSectionRepresentation hμ 2 g (LpSection.hermitianSumEquiv f).snd) := by
  have hg := (hμ g⁻¹).quasiMeasurePreserving
  refine WithLp.ofLp_injective 2 (Prod.ext (LpSection.ext _ _ ?_) (LpSection.ext _ _ ?_))
  · filter_upwards [LpSection.coeFn_hermitianSumEquiv_fst
        ((Φ₁.hermitianSum Φ₂).lpSectionRepresentation hμ 2 g f),
      (Φ₁.hermitianSum Φ₂).coeFn_lpSectionRepresentation hμ g f,
      Φ₁.coeFn_lpSectionRepresentation hμ g (LpSection.hermitianSumEquiv f).fst,
      hg.ae (LpSection.coeFn_hermitianSumEquiv_fst f)] with y h₁ h₂ h₃ h₄
    refine h₁.trans ?_
    rw [h₂, h₃, h₄]
    exact congrArg Prod.fst (toProd_hermitianSum_apply Φ₁ Φ₂ g y _)
  · filter_upwards [LpSection.coeFn_hermitianSumEquiv_snd
        ((Φ₁.hermitianSum Φ₂).lpSectionRepresentation hμ 2 g f),
      (Φ₁.hermitianSum Φ₂).coeFn_lpSectionRepresentation hμ g f,
      Φ₂.coeFn_lpSectionRepresentation hμ g (LpSection.hermitianSumEquiv f).snd,
      hg.ae (LpSection.coeFn_hermitianSumEquiv_snd f)] with y h₁ h₂ h₃ h₄
    refine h₁.trans ?_
    rw [h₂, h₃, h₄]
    exact congrArg Prod.snd (toProd_hermitianSum_apply Φ₁ Φ₂ g y _)

/-- **`L²` of an orthogonal direct sum as a representation.** The unitary
`L²(E₁ ⊕ E₂, μ) ≃ L²(E₁, μ) ⊕₂ L²(E₂, μ)` of `TauCeti.LpSection.hermitianSumEquiv` intertwines the
`L²`-section representation of the componentwise action on `TauCeti.HermitianSum 𝕜 E₁ E₂` with the
direct sum of the `L²`-section representations of `Φ₁` and `Φ₂`. -/
def lpSectionHermitianSumEquiv :
    ((Φ₁.hermitianSum Φ₂).lpSectionRepresentation hμ 2).Equiv
      ((Φ₁.lpSectionRepresentation hμ 2).withLpProd 2 (Φ₂.lpSectionRepresentation hμ 2)) :=
  .mk LpSection.hermitianSumEquiv.toContinuousLinearEquiv fun g ↦ ContinuousLinearMap.ext fun f ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContRepresentation.withLpProd_apply]
      using hermitianSumEquiv_lpSectionRepresentation_hermitianSum hμ Φ₁ Φ₂ g f

/-- The equivalence `L²(E₁ ⊕ E₂, μ) ≃ π₁ ⊕ π₂` is `TauCeti.LpSection.hermitianSumEquiv`. -/
@[simp]
theorem lpSectionHermitianSumEquiv_apply (f : LpSection 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    lpSectionHermitianSumEquiv hμ Φ₁ Φ₂ f = LpSection.hermitianSumEquiv f :=
  (rfl)

/-- The inverse of the equivalence `L²(E₁ ⊕ E₂, μ) ≃ π₁ ⊕ π₂` is the inverse of
`TauCeti.LpSection.hermitianSumEquiv`. -/
@[simp]
theorem lpSectionHermitianSumEquiv_symm_apply
    (f : WithLp 2 (LpSection 𝕜 F₁ E₁ 2 μ × LpSection 𝕜 F₂ E₂ 2 μ)) :
    (lpSectionHermitianSumEquiv hμ Φ₁ Φ₂).symm f = LpSection.hermitianSumEquiv.symm f :=
  (rfl)

/-- **Strong continuity of the representation on an orthogonal direct sum.** If the `L²`-section
representations of `Φ₁` and `Φ₂` are strongly continuous, so is that of the componentwise action
on `TauCeti.HermitianSum 𝕜 E₁ E₂`. -/
theorem continuous_lpSectionRepresentation_hermitianSum_apply [TopologicalSpace G]
    (hΦ₁ : ∀ f, Continuous fun g ↦ Φ₁.lpSectionRepresentation hμ 2 g f)
    (hΦ₂ : ∀ f, Continuous fun g ↦ Φ₂.lpSectionRepresentation hμ 2 g f)
    (f : LpSection 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    Continuous fun g ↦ (Φ₁.hermitianSum Φ₂).lpSectionRepresentation hμ 2 g f := by
  set e := lpSectionHermitianSumEquiv hμ Φ₁ Φ₂
  -- Transport the strong continuity of `π₁ ⊕ π₂` along the equivalence.
  have h := (e.symm.toContinuousLinearEquiv.continuous).comp
    (ContRepresentation.continuous_withLpProd_apply (p := 2) hΦ₁ hΦ₂ (e f))
  exact h.congr fun g ↦ (e.symm.toContIntertwiningMap.isIntertwining g (e f)).trans
    (congrArg _ (e.symm_apply_apply f))

end IsometricBundleAction

end TauCeti
