/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.ExternalProduct
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.ProductAction
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.SmoothAction
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.ProductAction
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.RestrictScalars

/-!
# The equivariant index of an external product for the product of two group actions

Let compact Lie groups `G₁` and `G₂` act smoothly on compact manifolds `M₁` and `M₂`, and smoothly
by fibrewise linear isometries (`TauCeti.IsometricBundleAction.IsContMDiff`) on Hermitian bundles
`E₀`, `E₁` over `M₁` and `F₀`, `F₁` over `M₂`. Let `a : E₀ → E₁` and `b : F₀ → F₁` be equivariant
elliptic symbols of a common order `m > 0`. Then `G₁ × G₂` acts on `M₁ × M₂`, and on the orthogonal
sums

`E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`

of external tensor products through the tensor products of the factor actions. This file proves the
equivariant quantization of the cut-off external product `A_χ = A_χ(a, a†, b, b†)`
(`TauCeti.sectionExternalProductCotangentSymbol`) and the comparison of its equivariant index with
that of an approximated Fredholm operator for this product action. The smoothness of the product
action and the equivariance of the external products `A` and `A_χ` follow from hypotheses on the
two factors; the invariance of the measure on `M₁ × M₂` under `G₁ × G₂` remains a hypothesis.

* There is an elliptic classical operator `R` of order `m` with principal symbol `A_χ` that
  commutes with the action of `G₁ × G₂`. For the direct sums without a Hermitian structure this is
  `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_adjoint_and_apply_eq`.
  The equivariant index `TauCeti.sectionChartSobolevEquivariantIndex` is defined for bundles with
  isometric actions, hence for operators between the orthogonal sums.
* Let `T : H^m(M₁ × M₂; E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` be closed as an operator in
  `L²`, equivariant and Fredholm. If a classical operator, not necessarily equivariant, is close
  enough to `T` in norm and has a principal symbol positive relative to the uncut external product
  `A(a, a†, b, b†)` (`TauCeti.sectionUncutExternalProductCotangentSymbol`), then `T` and `R` have
  the same equivariant index, a virtual representation of `G₁ × G₂`. This is
  `TauCeti.exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos`
  for the product action.

For first-order equivariant elliptic operators `P` and `Q` on the factors, the operator `T` to which
this applies is the even-to-odd block of `P ⊗ 1 + Γ ⊗ Q`, whose kernel and cokernel are sums of
tensor products of those of the factors.

## Main results

* `TauCeti.IsometricBundleAction.IsContMDiff.hermitianSum_externalTensor`: the product action on
  `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` is smooth.
* `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_hermitianSum_externalTensor`:
  the cut-off external product of equivariant elliptic symbols is the principal symbol of an
  elliptic operator that commutes with `G₁ × G₂`.
* `TauCeti.exists_pos_equivariantIndex_eq_of_re_inner_uncut_pos_hermitianSum_externalTensor`:
  a closed equivariant Fredholm operator approximated by classical operators positive relative to
  the uncut external product has the equivariant index of every such quantization.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the external product of equivariant elliptic operators and the multiplicativity of
  the equivariant index).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace TauCeti.IndependentProd

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace
  contMDiffSMul_prodEuclideanChartedSpace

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
  {EG₁ : Type*} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  {HG₁ : Type*} [TopologicalSpace HG₁] {IG₁ : ModelWithCorners ℝ EG₁ HG₁}
  [TopologicalSpace G₁] [ChartedSpace HG₁ G₁]
  {EG₂ : Type*} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂]
  {HG₂ : Type*} [TopologicalSpace HG₂] {IG₂ : ModelWithCorners ℝ EG₂ HG₂}
  [TopologicalSpace G₂] [ChartedSpace HG₂ G₂]
  {Φ₀ : IsometricBundleAction ℂ V₀ E₀ G₁} {Φ₁ : IsometricBundleAction ℂ V₁ E₁ G₁}
  {Ψ₀ : IsometricBundleAction ℂ W₀ F₀ G₂} {Ψ₁ : IsometricBundleAction ℂ W₁ F₁ G₂}
  (hΦ₀ : Φ₀.IsContMDiff IG₁ 𝓘(ℝ, CoordinateSpace n₁) ∞)
  (hΦ₁ : Φ₁.IsContMDiff IG₁ 𝓘(ℝ, CoordinateSpace n₁) ∞)
  (hΨ₀ : Ψ₀.IsContMDiff IG₂ 𝓘(ℝ, CoordinateSpace n₂) ∞)
  (hΨ₁ : Ψ₁.IsContMDiff IG₂ 𝓘(ℝ, CoordinateSpace n₂) ∞)

include hΦ₀ hΦ₁ hΨ₀ hΨ₁

-- This is the composite `(hΦ₀.externalTensor hΨ₀).hermitianSum (hΦ₁.externalTensor hΨ₁)`, stated
-- once in this small context. It occurs in the public statement of the comparison theorem below;
-- with the composite written out at its occurrences there, the elaboration of that theorem, in its
-- larger context of instance hypotheses, exceeds the default heartbeat limit.
/-- The product action of `G₁ × G₂` on the orthogonal sum `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` over `M₁ × M₂` is
smooth in trivializations when the actions of `G₁` on `E₀`, `E₁` and of `G₂` on `F₀`, `F₁` are. This
is the smoothness from which the strong continuity of the representations below is derived. -/
theorem IsometricBundleAction.IsContMDiff.hermitianSum_externalTensor :
    ((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁)).IsContMDiff (IG₁.prod IG₂)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ :=
  (hΦ₀.externalTensor hΨ₀).hermitianSum (hΦ₁.externalTensor hΨ₁)

variable [T2Space M₁] [CompactSpace M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [T2Space M₂] [CompactSpace M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]
  [VectorBundle ℝ V₀ E₀] [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  [VectorBundle ℝ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
  [VectorBundle ℝ W₀ F₀] [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  [VectorBundle ℝ W₁ F₁] [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)]
  -- The real smooth structures of the two orthogonal sums are hypotheses, as for the equivariant
  -- index of the external product under a general group action.
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [LieGroup IG₁ ∞ G₁] [ContMDiffSMul IG₁ 𝓘(ℝ, CoordinateSpace n₁) ∞ G₁ M₁]
  [LieGroup IG₂ ∞ G₂] [ContMDiffSMul IG₂ 𝓘(ℝ, CoordinateSpace n₂) ∞ G₂ M₂]
  [FiniteDimensional ℝ EG₁] [IG₁.Boundaryless] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [T2Space G₁] [FiniteDimensional ℝ EG₂] [IG₂.Boundaryless] [IsTopologicalGroup G₂]
  [CompactSpace G₂] [T2Space G₂]

/-! ### The equivariant quantization -/

/-- **Equivariant quantization of the cut-off external product between orthogonal sums.** Let the
compact Lie groups `G₁` and `G₂` act smoothly on `M₁` and `M₂`, and by the smooth isometric actions
`Φ₀`, `Φ₁` on `E₀`, `E₁` and `Ψ₀`, `Ψ₁` on `F₀`, `F₁`. Let `a : E₀ → E₁` and `b : F₀ → F₁` be
equivariant smooth homogeneous symbols of degree `m`, bijective at nonzero covectors, let `q₁`, `q₂`
be invariant smooth homogeneous functions of a common degree `k > 0`, positive at nonzero covectors,
and let the Hermitian metrics be smooth. Then there is an elliptic classical pseudodifferential
operator `R : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` of order `m` whose principal symbol is
the cut-off external product `A_χ(a, a†, b, b†)` and which commutes with the action of
`G₁ × G₂`. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_hermitianSum_externalTensor
    {m : ℝ} (χ : ConicCutoff)
    {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ} {k : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (hq₁G : ∀ (g : G₁) x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ),
      q₁ (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁)
        (g • · : M₁ → M₁) (g⁻¹ • x))) = q₁ x ξ)
    (hq₂G : ∀ (h : G₂) y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ),
      q₂ (h⁻¹ • y) (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂)
        (h • · : M₂ → M₂) (h⁻¹ • y))) = q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (ha' : ∀ x ξ, ξ ≠ 0 → Function.Bijective (a x ξ))
    (hb' : ∀ y η, η ≠ 0 → Function.Bijective (b y η))
    (haG : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) (u : E₀ (g⁻¹ • x)),
      Φ₁ g x (a (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁)
        (g • · : M₁ → M₁) (g⁻¹ • x))) u) = a x ξ (Φ₀ g x u))
    (hbG : ∀ h y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) (w : F₀ (h⁻¹ • y)),
      Ψ₁ h y (b (h⁻¹ • y) (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂)
        (h • · : M₂ → M₂) (h⁻¹ • y))) w) = b y η (Ψ₀ h y w))
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁) :
    ∃ R ∈ sectionClassicalPseudodifferentialOperators
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (E := HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (F := HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))
        (M := M₁ × M₂) (n := n₁ + n₂) m,
      IsSectionClassicalElliptic m R ∧
      (∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
        (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
          sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
            (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap) ∧
      ∀ (g : G₁ × G₂) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
          ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
        (∀ p, v p =
          (Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
        ∀ p, R v p =
          (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p (R u (g⁻¹ • p)) := by
  -- The symbol, read on the fibres of the orthogonal sums, is smooth and homogeneous.
  -- `HermitianSum ℂ E₁ E₂` is a copy of `E₁ ×ᵇ E₂` with the same trivializations, and
  -- `HermitianSum.toProd` is the identity of a fibre, so this is, by definition, the statement for
  -- the symbol between the direct sums `×ᵇ`.
  have hs : (fun (p : M₁ × M₂) ζ ↦ (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
      sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap) ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂)
        (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
        (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) m :=
    sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols_real χ hk
      hq₁ hq₂ hq₁pos hq₂pos ha hb hE₀ hE₁ hF₀ hF₁
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₁) ∞ G₁ M₁ :=
    ContMDiffSMul.contMDiffConstSMul IG₁
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₂) ∞ G₂ M₂ :=
    ContMDiffSMul.contMDiffConstSMul IG₂
  open IsometricBundleAction in
  obtain ⟨R, hR, hRs, hRG⟩ :=
    exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_of_isContMDiff
      (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁) (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁) hs
      (hermitianSum_externalTensor_sectionExternalProductCotangentSymbol_adjoint haG hbG χ hq₁G
        hq₂G)
  refine ⟨R, hR, ?_, fun p ζ _ ↦ by rw [hRs], hRG⟩
  -- `A_χ` is bijective at nonzero covectors, so `R` is elliptic.
  refine isSectionClassicalElliptic_iff.2 fun p ↦ isSectionClassicalEllipticAt_iff.2 fun ζ hζ ↦ ?_
  rw [hRs]
  exact (HermitianSum.toProd p).symm.bijective.comp
    ((bijective_sectionExternalProductCotangentSymbol_adjoint χ q₁ q₂ a b
      (fun x ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x))
      (fun y ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y))
      hq₁pos hq₂pos ha' hb' hζ).comp (HermitianSum.toProd p).bijective)

/-! ### The comparison -/

variable [SecondCountableTopology M₁] [MeasurableSpace M₁] [BorelSpace M₁]
  [SecondCountableTopology M₂] [MeasurableSpace M₂] [BorelSpace M₂]
  [ContinuousFiberNorm V₀ E₀] [ContinuousFiberNorm V₁ E₁] [ContinuousFiberNorm W₀ F₀]
  [ContinuousFiberNorm W₁ F₁]
  {μ : Measure (M₁ × M₂)} [IsFiniteMeasure μ]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace (n₁ + n₂)) μ}
  {κ ι ν ο : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype ο]
  {e : κ → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : κ → Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)))}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {β : Module.Basis ι ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {e' : ν → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ν → Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)))}
  [∀ j, MemTrivializationAtlas (t' j)]
  {θ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hθ : ∀ j, tsupport (θ j) ⊆ (t' j).baseSet}
  {β' : Module.Basis ο ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hθφ : ∀ j, ∀ y ∈ tsupport (φ j), θ j ((e' j).symm y) = 1}
  {hμG : ∀ g : G₁ × G₂, MeasurePreserving (g • ·) μ μ}

/-- **Comparison of equivariant indices for the product of two actions.** Let the compact Lie groups
`G₁` and `G₂` act smoothly on `M₁` and `M₂`, and by the smooth isometric actions `Φ₀`, `Φ₁` on
`E₀`, `E₁` and `Ψ₀`, `Ψ₁` on `F₀`, `F₁`, and let the product action preserve `μ`. Let
`T : H^m(M₁ × M₂; E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁, μ)`, for `m > 0`, be a bounded operator
such that the partial operator `[x] ↦ T x` in `L²` is closed, commutes with the actions of `G₁ × G₂`
and is Fredholm on its graph space.

Then there is a `δ > 0` such that, whenever a classical operator `P` of order `m` has extension
`H^m → H⁰ = L²` within `δ` of `T` in norm, and its principal symbol is positive relative to the
uncut external product `A(a, a†, b, b†)` of equivariant elliptic symbols `a` and `b` of order `m`,
the equivariant index of `T` is that of every equivariant elliptic operator `R` whose principal
symbol is the cut-off external product `A_χ(a, a†, b, b†)`, with invariant functions `q₁`, `q₂` in
the ratios of the cutoffs. Neither `P` nor its symbol need be equivariant. Such an `R` exists by
`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_hermitianSum_externalTensor`.

This is
`TauCeti.exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos`
for the product action. The smoothness of that action, and the equivariance of the two external
products, follow from the hypotheses on the factors. -/
theorem exists_pos_equivariantIndex_eq_of_re_inner_uncut_pos_hermitianSum_externalTensor
    [NeZero (n₁ + n₂)]
    {m : ℝ} (hm : 0 < m)
    {T : sectionChartSobolevSpace he ψ t ρ hρ β m →L[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 μ}
    (hTcl :
      ((sectionChartSobolevToLpSection μ he ψ t ρ hρ β hμ hψ hρψ hm.le).toLinearMap.domainOperator
        T.toLinearMap (sectionChartSobolevToLpSection_injective he ψ t ρ hρ β hμ hψ hρψ
          hm.le)).IsClosed)
    (hTf :
      ((sectionChartSobolevToLpSection μ he ψ t ρ hρ β hμ hψ hρψ hm.le).toLinearMap.domainOperator
        T.toLinearMap (sectionChartSobolevToLpSection_injective he ψ t ρ hρ β hμ hψ hρψ
          hm.le)).IsEquivariant
      (((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁)).lpSectionRepresentation hμG 2)
      (((Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁)).lpSectionRepresentation hμG 2))
    (hTF : (LinearPMap.graphSndIntertwiningMap hTf).toContinuousLinearMap.IsFredholm) :
    ∃ δ > 0, ∀ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯,
      P ∈ sectionClassicalPseudodifferentialOperators m →
      ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' θ hθ β' hμ hφ hθφ :
            sectionChartSobolevSpace he' φ t' θ hθ β' 0 →L[ℂ]
              LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
                (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ β he' φ t' θ hθ β' P m 0 - T‖ < δ →
      ∀ (χ : ConicCutoff)
        {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
        {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ} {k : ℝ} (hk : 0 < k)
        (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
        (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
        (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
        (hq₁G : ∀ (g : G₁) x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ),
          q₁ (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁)
            (g • · : M₁ → M₁) (g⁻¹ • x))) = q₁ x ξ)
        (hq₂G : ∀ (h : G₂) y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ),
          q₂ (h⁻¹ • y) (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂)
            (h • · : M₂ → M₂) (h⁻¹ • y))) = q₂ y η)
        {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
        {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
        (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
        (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
        (ha' : ∀ x ξ, ξ ≠ 0 → Function.Bijective (a x ξ))
        (hb' : ∀ y η, η ≠ 0 → Function.Bijective (b y η))
        (haG : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) (u : E₀ (g⁻¹ • x)),
          Φ₁ g x (a (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁)
            (g • · : M₁ → M₁) (g⁻¹ • x))) u) = a x ξ (Φ₀ g x u))
        (hbG : ∀ h y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) (w : F₀ (h⁻¹ • y)),
          Ψ₁ h y (b (h⁻¹ • y) (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂)
            (h • · : M₂ → M₂) (h⁻¹ • y))) w) = b y η (Ψ₀ h y w))
        (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
          IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
        (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
          IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
        (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
          IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
        (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
          IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁)
        {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
            ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
        (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
        (hRe : IsSectionClassicalElliptic m R)
        (hRG : ∀ (g : G₁ × G₂) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
          (∀ p, v p =
            (Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
          ∀ p, R v p =
            (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p (R u (g⁻¹ • p)))
        (_ : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
          (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
            sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
              (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap),
      (∀ p ζ, ζ ≠ 0 →
        ∀ v : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p, v ≠ 0 →
        0 < RCLike.re ⟪(HermitianSum.toProd p).symm (sectionUncutExternalProductCotangentSymbol a
          (sectionSymbolAdjoint V₀ V₁ a) b (sectionSymbolAdjoint W₀ W₁ b) p ζ
            (HermitianSum.toProd p v)), sectionClassicalPrincipalSymbol m P p ζ v⟫_ℂ) →
      (LinearPMap.graphSndIntertwiningMap hTf).equivariantIndex hTF
          (LinearPMap.continuous_graphSpaceRepresentation_apply hTf
            ((hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).continuous_lpSectionRepresentation_apply
              hμG ENNReal.ofNat_ne_top)
            ((hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁).continuous_lpSectionRepresentation_apply
              hμG ENNReal.ofNat_ne_top))
          ((hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁).continuous_lpSectionRepresentation_apply
              hμG ENNReal.ofNat_ne_top) =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ β hψ hρψ he' φ t' θ hθ β' hφ hθφ hm.le
          _ _ hμG hR hRe
          (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).exists_contMDiffSection_apply_eq hRG
          ((hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).continuous_lpSectionRepresentation_apply
              hμG ENNReal.ofNat_ne_top)
          ((hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁).continuous_lpSectionRepresentation_apply
              hμG ENNReal.ofNat_ne_top) := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₁) ∞ G₁ M₁ :=
    ContMDiffSMul.contMDiffConstSMul IG₁
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₂) ∞ G₂ M₂ :=
    ContMDiffSMul.contMDiffConstSMul IG₂
  refine
    (exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos
      (he' := he') (φ := φ) (t' := t') (θ := θ) (hθ := hθ) (β' := β') (hφ := hφ) (hθφ := hθφ)
      (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁)
      (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁) hm hTcl hTf hTF).imp
      fun δ hδ ↦ ⟨hδ.1, fun P hP hPT χ _ _ _ hk hq₁ hq₂ hq₁pos hq₂pos hq₁G hq₂G _ _ ha hb ha' hb'
        haG hbG hE₀ hE₁ hF₀ hF₁ _ hR hRe hRG hRA hPA ↦ ?_⟩
  open IsometricBundleAction in
  exact hδ.2 P hP hPT χ hk hq₁ hq₂ hq₁pos hq₂pos ha hb ha' hb' hE₀ hE₁ hF₀ hF₁
    (hermitianSum_externalTensor_sectionUncutExternalProductCotangentSymbol_adjoint haG hbG)
    (hermitianSum_externalTensor_sectionExternalProductCotangentSymbol_adjoint haG hbG χ hq₁G
      hq₂G) hR hRe hRG hRA hPA

end TauCeti
