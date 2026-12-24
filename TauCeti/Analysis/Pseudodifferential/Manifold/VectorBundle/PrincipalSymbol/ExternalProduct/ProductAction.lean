/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Uncut
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.IsometricAction
public import TauCeti.Topology.VectorBundle.IsometricAction.HermitianSum

/-!
# External products of equivariant symbols are equivariant

Let groups `G₁` and `G₂` act by diffeomorphisms on manifolds `M₁` and `M₂`, and by fibrewise linear
isometries (`TauCeti.IsometricBundleAction`) on Hermitian bundles `E₀`, `E₁` over `M₁` and `F₀`,
`F₁` over `M₂`. Then `G₁ × G₂` acts on `M₁ × M₂` coordinatewise, and on the orthogonal sums
`E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` (`TauCeti.HermitianSum`) through the tensor products of
the factor actions (`TauCeti.IsometricBundleAction.externalTensor`,
`TauCeti.IsometricBundleAction.hermitianSum`).

A symbol `a : E₀ → E₁` on `M₁` is *equivariant* when the actions `Φ₀` on `E₀` and `Φ₁` on `E₁`
intertwine it: `Φ₁ g x (a(g⁻¹ x, ξ ∘ dg) u) = a(x, ξ) (Φ₀ g x u)` for `u` in the fibre of `E₀` over
`g⁻¹ x`. This file shows that for equivariant symbols `a : E₀ → E₁` and `b : F₀ → F₁` the uncut
external product `A(a, a†, b, b†)` (`TauCeti.sectionUncutExternalProductCotangentSymbol`) and, for
invariant functions `q₁`, `q₂` in the ratios of the cutoffs, the cut-off external product
`A_χ(a, a†, b, b†)` (`TauCeti.sectionExternalProductCotangentSymbol`) are equivariant for the
product actions. No hypothesis on the adjoint symbols `a†`, `b†` is needed, since the actions are
isometric.

The invariance of the two external products under conjugation by general families of invertible
fibre maps covering diffeomorphisms is
`TauCeti.prodMap_sectionUncutExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`
and `TauCeti.prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`.
Here the fibre maps are those of isometric actions, whose inverses and adjoints are determined, and
the external products act between the orthogonal sums, on which the equivariant index is defined.

## Main results

* `TauCeti.IsometricBundleAction.hermitianSum_externalTensor_sectionUncutExternalProductCotangentSymbol`:
  the uncut external product of equivariant symbols is equivariant.
* `TauCeti.IsometricBundleAction.hermitianSum_externalTensor_sectionExternalProductCotangentSymbol`:
  the cut-off external product of equivariant symbols is equivariant.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the external product of equivariant elliptic operators).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold TauCeti.IndependentProd

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

namespace IsometricBundleAction

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℂ V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℂ V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℂ W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℂ W₁ F₁]
  {G₁ : Type*} [Group G₁] [MulAction G₁ M₁] {G₂ : Type*} [Group G₂] [MulAction G₂ M₂]

section Fibre

variable (Φ₀ : IsometricBundleAction ℂ V₀ E₀ G₁) (Φ₁ : IsometricBundleAction ℂ V₁ E₁ G₁)
  (Ψ₀ : IsometricBundleAction ℂ W₀ F₀ G₂) (Ψ₁ : IsometricBundleAction ℂ W₁ F₁ G₂)

/-- The fibre map of the external tensor product of two isometric actions is the algebraic tensor
product of their fibre maps. -/
private theorem externalTensor_apply_eq_map (g : G₁ × G₂) (p : M₁ × M₂)
    (u : ExternalTensor ℂ E₀ F₀ (g⁻¹ • p)) :
    Φ₀.externalTensor Ψ₀ g p u =
      (TensorProduct.map (Φ₀ g.1 p.1).toLinearMap (Ψ₀ g.2 p.2).toLinearMap :
        ExternalTensor ℂ E₀ F₀ (g⁻¹ • p) →ₗ[ℂ] ExternalTensor ℂ E₀ F₀ p) u := by
  rw [IsometricBundleAction.externalTensor_apply]
  exact ExternalTensor.mapIsometry_apply (p := (g.1⁻¹ • p.1, g.2⁻¹ • p.2)) (q := p)
    (Φ₀ g.1 p.1) (Ψ₀ g.2 p.2) u

/-- The algebraic tensor product of the inverse fibre maps inverts the fibre map of the external
tensor product of two isometric actions. -/
private theorem map_symm_externalTensor_apply (g : G₁ × G₂) (p : M₁ × M₂)
    (u : ExternalTensor ℂ E₀ F₀ (g⁻¹ • p)) :
    (TensorProduct.map (Φ₀.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap
        (Ψ₀.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap :
        ExternalTensor ℂ E₀ F₀ p →ₗ[ℂ] ExternalTensor ℂ E₀ F₀ (g⁻¹ • p))
      (Φ₀.externalTensor Ψ₀ g p u) = u := by
  rw [externalTensor_apply_eq_map]
  have h₁ : (Φ₀.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap ∘ₗ
      (Φ₀ g.1 p.1).toLinearMap = LinearMap.id :=
    LinearMap.ext (Φ₀.linearIsometryEquiv_symm_apply_apply g.1 p.1)
  have h₂ : (Ψ₀.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap ∘ₗ
      (Ψ₀ g.2 p.2).toLinearMap = LinearMap.id :=
    LinearMap.ext (Ψ₀.linearIsometryEquiv_symm_apply_apply g.2 p.2)
  have h := TensorProduct.map_comp (Φ₀.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap
    (Ψ₀.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap (Φ₀ g.1 p.1).toLinearMap
    (Ψ₀ g.2 p.2).toLinearMap
  rw [h₁, h₂, TensorProduct.map_id] at h
  exact (DFunLike.congr_fun h u).symm

/-- Let `S'` and `S` be linear maps between the fibres of the direct sums over `g⁻¹ • p` and `p`. If
conjugation by the componentwise algebraic tensor products of the fibre maps and of their inverses
takes `S'` to `S`, then the actions on the orthogonal sums intertwine `S'` and `S`. -/
private theorem hermitianSum_externalTensor_apply_toProd_symm (g : G₁ × G₂) (p : M₁ × M₂)
    {S : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p}
    {S' : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) (g⁻¹ • p) →ₗ[ℂ]
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) (g⁻¹ • p)}
    (h : ∀ v, LinearMap.prodMap
      (TensorProduct.map (Φ₁ g.1 p.1).toLinearMap
        (Ψ₀ g.2 p.2).toLinearMap :
          ExternalTensor ℂ E₁ F₀ (g⁻¹ • p) →ₗ[ℂ] ExternalTensor ℂ E₁ F₀ p)
      (TensorProduct.map (Φ₀ g.1 p.1).toLinearMap
        (Ψ₁ g.2 p.2).toLinearMap :
          ExternalTensor ℂ E₀ F₁ (g⁻¹ • p) →ₗ[ℂ] ExternalTensor ℂ E₀ F₁ p)
      (S' (LinearMap.prodMap
        (TensorProduct.map (Φ₀.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap
          (Ψ₀.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap :
            ExternalTensor ℂ E₀ F₀ p →ₗ[ℂ] ExternalTensor ℂ E₀ F₀ (g⁻¹ • p))
        (TensorProduct.map (Φ₁.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap
          (Ψ₁.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap :
            ExternalTensor ℂ E₁ F₁ p →ₗ[ℂ] ExternalTensor ℂ E₁ F₁ (g⁻¹ • p)) v)) = S v)
    (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) (g⁻¹ • p)) :
    (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p
        ((HermitianSum.toProd _).symm (S' (HermitianSum.toProd _ w))) =
      (HermitianSum.toProd p).symm (S (HermitianSum.toProd p
        ((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p w))) := by
  rw [LinearEquiv.eq_symm_apply, IsometricBundleAction.toProd_hermitianSum_apply,
    IsometricBundleAction.toProd_hermitianSum_apply, LinearEquiv.apply_symm_apply, ← h]
  have hw : LinearMap.prodMap
        (TensorProduct.map (Φ₀.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap
          (Ψ₀.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap :
            ExternalTensor ℂ E₀ F₀ p →ₗ[ℂ] ExternalTensor ℂ E₀ F₀ (g⁻¹ • p))
        (TensorProduct.map (Φ₁.linearIsometryEquiv g.1 p.1).symm.toLinearEquiv.toLinearMap
          (Ψ₁.linearIsometryEquiv g.2 p.2).symm.toLinearEquiv.toLinearMap :
            ExternalTensor ℂ E₁ F₁ p →ₗ[ℂ] ExternalTensor ℂ E₁ F₁ (g⁻¹ • p))
        (Φ₀.externalTensor Ψ₀ g p (HermitianSum.toProd _ w).1,
          Φ₁.externalTensor Ψ₁ g p (HermitianSum.toProd _ w).2) = HermitianSum.toProd _ w :=
    Prod.ext (map_symm_externalTensor_apply Φ₀ Ψ₀ g p _)
      (map_symm_externalTensor_apply Φ₁ Ψ₁ g p _)
  refine Eq.trans ?_ (congrArg _ (congrArg S' hw)).symm
  exact Prod.ext (externalTensor_apply_eq_map Φ₁ Ψ₀ g p _) (externalTensor_apply_eq_map Φ₀ Ψ₁ g p _)

end Fibre

section Invariance

variable [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₁) ∞ G₁ M₁]
  [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₂) ∞ G₂ M₂]
  {Φ₀ : IsometricBundleAction ℂ V₀ E₀ G₁} {Φ₁ : IsometricBundleAction ℂ V₁ E₁ G₁}
  {Ψ₀ : IsometricBundleAction ℂ W₀ F₀ G₂} {Ψ₁ : IsometricBundleAction ℂ W₁ F₁ G₂}
  {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
  {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
  (haG : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) (u : E₀ (g⁻¹ • x)),
    Φ₁ g x (a (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁)
      (g • · : M₁ → M₁) (g⁻¹ • x))) u) = a x ξ (Φ₀ g x u))
  (hbG : ∀ h y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) (w : F₀ (h⁻¹ • y)),
    Ψ₁ h y (b (h⁻¹ • y) (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂)
      (h • · : M₂ → M₂) (h⁻¹ • y))) w) = b y η (Ψ₀ h y w))
include haG hbG

/-- **Products of isometric actions intertwine the uncut external product.** Let `Φ₀`, `Φ₁` be
isometric actions of `G₁` on `E₀`, `E₁` and `Ψ₀`, `Ψ₁` isometric actions of `G₂` on `F₀`, `F₁`,
covering actions on `M₁` and `M₂` by diffeomorphisms, and let `a : E₀ → E₁` and `b : F₀ → F₁` be
equivariant symbols: `Φ₁ g x (a(g⁻¹ x, ξ ∘ dg) u) = a(x, ξ) (Φ₀ g x u)`, and similarly for `b`. Then
the uncut external product `A(a, a†, b, b†)`, read on the fibres of the orthogonal sums, is
equivariant for the product actions of `G₁ × G₂` on `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and
`E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`. -/
theorem hermitianSum_externalTensor_sectionUncutExternalProductCotangentSymbol
    (g : G₁ × G₂) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) (g⁻¹ • p)) :
    (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p
        ((HermitianSum.toProd _).symm (sectionUncutExternalProductCotangentSymbol a
          (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) (g⁻¹ • p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (g • · : M₁ × M₂ → M₁ × M₂) (g⁻¹ • p))) (HermitianSum.toProd _ w))) =
      (HermitianSum.toProd p).symm (sectionUncutExternalProductCotangentSymbol a
        (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) p ζ
          (HermitianSum.toProd p
            ((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p w))) := by
  refine hermitianSum_externalTensor_apply_toProd_symm Φ₀ Φ₁ Ψ₀ Ψ₁ g p (fun v ↦ ?_) w
  exact prodMap_sectionUncutExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean
    (V₀ := V₀) (V₁ := V₁) (W₀ := W₀) (W₁ := W₁) (a := a) (b := b)
    (Diffeomorph.constSmul 𝓘(ℝ, CoordinateSpace n₁) ∞ g.1)
    (Diffeomorph.constSmul 𝓘(ℝ, CoordinateSpace n₂) ∞ g.2)
    (fun x ↦ (Φ₀ g.1 x).toLinearMap)
    (fun x ↦ (Φ₀.linearIsometryEquiv g.1 x).symm.toLinearEquiv.toLinearMap)
    (fun x ↦ (Φ₁ g.1 x).toLinearMap)
    (fun x ↦ (Φ₁.linearIsometryEquiv g.1 x).symm.toLinearEquiv.toLinearMap)
    (fun y ↦ (Ψ₀ g.2 y).toLinearMap)
    (fun y ↦ (Ψ₀.linearIsometryEquiv g.2 y).symm.toLinearEquiv.toLinearMap)
    (fun y ↦ (Ψ₁ g.2 y).toLinearMap)
    (fun y ↦ (Ψ₁.linearIsometryEquiv g.2 y).symm.toLinearEquiv.toLinearMap)
    (Φ₀.apply_linearIsometryEquiv_symm_apply g.1)
    (Φ₁.apply_linearIsometryEquiv_symm_apply g.1)
    (Ψ₀.apply_linearIsometryEquiv_symm_apply g.2)
    (Ψ₁.apply_linearIsometryEquiv_symm_apply g.2)
    (Φ₀.inner_apply_eq_inner_linearIsometryEquiv_symm g.1)
    (Φ₁.inner_apply_eq_inner_linearIsometryEquiv_symm g.1)
    (Ψ₀.inner_apply_eq_inner_linearIsometryEquiv_symm g.2)
    (Ψ₁.inner_apply_eq_inner_linearIsometryEquiv_symm g.2)
    (fun x ξ u ↦ (haG g.1 x ξ _).trans
      (congrArg (a x ξ) (Φ₀.apply_linearIsometryEquiv_symm_apply g.1 x u)))
    (fun y η w ↦ (hbG g.2 y η _).trans
      (congrArg (b y η) (Ψ₀.apply_linearIsometryEquiv_symm_apply g.2 y w)))
    p ζ v

/-- **Products of isometric actions intertwine the cut-off external product.** In the setting of
`TauCeti.IsometricBundleAction.hermitianSum_externalTensor_sectionUncutExternalProductCotangentSymbol`,
let the functions `q₁` and `q₂` on the cotangent bundles, whose ratios enter the cutoffs, be
invariant. Then the cut-off external product `A_χ(a, a†, b, b†)`, read on the fibres of the
orthogonal sums, is equivariant for the product actions of `G₁ × G₂`. -/
theorem hermitianSum_externalTensor_sectionExternalProductCotangentSymbol (χ : ConicCutoff)
    {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁G : ∀ (g : G₁) x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ),
      q₁ (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁)
        (g • · : M₁ → M₁) (g⁻¹ • x))) = q₁ x ξ)
    (hq₂G : ∀ (h : G₂) y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ),
      q₂ (h⁻¹ • y) (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂)
        (h • · : M₂ → M₂) (h⁻¹ • y))) = q₂ y η)
    (g : G₁ × G₂) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) (g⁻¹ • p)) :
    (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p
        ((HermitianSum.toProd _).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
          (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) (g⁻¹ • p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (g • · : M₁ × M₂ → M₁ × M₂) (g⁻¹ • p))) (HermitianSum.toProd _ w))) =
      (HermitianSum.toProd p).symm (sectionExternalProductCotangentSymbol χ q₁ q₂ a
        (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) p ζ
          (HermitianSum.toProd p
            ((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p w))) := by
  refine hermitianSum_externalTensor_apply_toProd_symm Φ₀ Φ₁ Ψ₀ Ψ₁ g p (fun v ↦ ?_) w
  exact prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean
    (V₀ := V₀) (V₁ := V₁) (W₀ := W₀) (W₁ := W₁) χ q₁ q₂ a b
    (Diffeomorph.constSmul 𝓘(ℝ, CoordinateSpace n₁) ∞ g.1)
    (Diffeomorph.constSmul 𝓘(ℝ, CoordinateSpace n₂) ∞ g.2)
    (fun x ↦ (Φ₀ g.1 x).toLinearMap)
    (fun x ↦ (Φ₀.linearIsometryEquiv g.1 x).symm.toLinearEquiv.toLinearMap)
    (fun x ↦ (Φ₁ g.1 x).toLinearMap)
    (fun x ↦ (Φ₁.linearIsometryEquiv g.1 x).symm.toLinearEquiv.toLinearMap)
    (fun y ↦ (Ψ₀ g.2 y).toLinearMap)
    (fun y ↦ (Ψ₀.linearIsometryEquiv g.2 y).symm.toLinearEquiv.toLinearMap)
    (fun y ↦ (Ψ₁ g.2 y).toLinearMap)
    (fun y ↦ (Ψ₁.linearIsometryEquiv g.2 y).symm.toLinearEquiv.toLinearMap)
    (Φ₀.apply_linearIsometryEquiv_symm_apply g.1)
    (Φ₁.apply_linearIsometryEquiv_symm_apply g.1)
    (Ψ₀.apply_linearIsometryEquiv_symm_apply g.2)
    (Ψ₁.apply_linearIsometryEquiv_symm_apply g.2)
    (Φ₀.inner_apply_eq_inner_linearIsometryEquiv_symm g.1)
    (Φ₁.inner_apply_eq_inner_linearIsometryEquiv_symm g.1)
    (Ψ₀.inner_apply_eq_inner_linearIsometryEquiv_symm g.2)
    (Ψ₁.inner_apply_eq_inner_linearIsometryEquiv_symm g.2)
    (fun x ξ u ↦ (haG g.1 x ξ _).trans
      (congrArg (a x ξ) (Φ₀.apply_linearIsometryEquiv_symm_apply g.1 x u)))
    (fun y η w ↦ (hbG g.2 y η _).trans
      (congrArg (b y η) (Ψ₀.apply_linearIsometryEquiv_symm_apply g.2 y w)))
    (hq₁G g.1) (hq₂G g.2) p ζ v

end Invariance

end IsometricBundleAction

end TauCeti
