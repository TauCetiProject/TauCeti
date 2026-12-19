/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.ContMDiff

/-!
# Truncated amplifications on external tensor products have order `-∞`

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ²`, with finite measures `μ` and `ν`
having smooth positive densities, and let `E → M` and `E₂ → N` be smooth complex vector bundles
whose Hermitian metrics are smooth. Chart `M × N` on `ℝⁿ⁺ⁿ²` by products of charts
(`TauCeti.prodEuclideanChartedSpace`), so that the classical pseudodifferential operators between
bundles over `M × N` are defined, and give the complex external tensor product `E ⊠ E₂` its
tensor product Hermitian metric. The space `L²(E ⊠ E₂, μ ⊗ ν)` is the completed Hilbert tensor
product `L²(E, μ) ⊗̂ L²(E₂, ν)` through the unitary `U` sending `f ⊗ g` to `(x, y) ↦ f x ⊗ g y`
(`TauCeti.LpSection.completedTensorProdEquiv`), so Hilbert bases `b` of `L²(E, μ)` and `b'` of
`L²(E₂, ν)` give the product basis `B = b ⊠ b'` of `L²(E ⊠ E₂, μ ⊗ ν)`
(`HilbertBasis.externalTensor`).

This file shows that when the vectors `bᵢ` and `b'ⱼ` involved are classes of smooth sections `uᵢ`
and `vⱼ`, as for the eigenbases of elliptic operators, every linear map `T` from
`L²(E ⊠ E₂, μ ⊗ ν)` to `L²(F', μ ⊗ ν)`, for any smooth complex bundle `F'` over `M × N`, sending
the vectors `B (i, j)`, `(i, j) ∈ s`, of a finite set `s` to classes of smooth sections, composed
with the projection `Π_s` onto these vectors, is given on smooth sections by an operator of order
`-∞` on `M × N`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod`).
In particular this holds for the amplification `S ⊗ 1` of a bounded operator
`S : L²(E, μ) → L²(F, μ)`, read on `L²(E ⊠ E₂)` through `U`, as soon as `S` sends the `bᵢ`
involved to classes of smooth sections `wᵢ`, as a smoothing operator does
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_rTensorCompletion`), and
for `1 ⊗ S'` with `S' : L²(E₂, ν) → L²(F₂, ν)`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_lTensorCompletion`).

Truncations `T Π_R`, with `Π_R` the spectral truncation at `R²` of the shifted connection
Laplacian of `E ⊠ E₂`, which keeps finitely many products of eigensections, are how the bounded
amplified terms `S ⊗ 1` of the external product of two elliptic operators, such as the smoothing
remainders of the factors, are approximated by finite-rank operators in the operator norm from
`H¹`; for real bundles the error is at most `‖S‖ / R`
(`CovariantDerivative.SobolevH1.norm_comp_toLp_sub_comp_projection_tensorProduct_comp_toLp_le`).
This file does not treat `Π_R` itself: it covers truncations `Π_s` by finitely many product-basis
vectors that are classes of smooth sections, and `T Π_R` is an instance once `Π_R` is identified
with such a projection. The truncated operators
`T Π_s` are operators of order `-∞` between bundles over `M × N`, so that they may be added to
classical pseudodifferential operators on the product. This is the bundle form of
`TauCeti.Manifold.SobolevH1.exists_rTensorCompletion_comp_projection_eq_integralOperatorL2`
for functions.

## The argument

The operator `T Π_s` sends `f` to `∑_{(i, j) ∈ s} ⟪B (i, j), f⟫ T B (i, j)`, where `B (i, j)` is
the class of the smooth section `(x, y) ↦ uᵢ x ⊗ vⱼ y` (`ContMDiffSection.externalTensorComplex`,
read in Euclidean charts by `ContMDiffSection.prodEuclideanChartedSpace`; its class is computed by
`ContMDiffSection.toLp_eq_prodTmul`) and `T B (i, j)` is the class of a smooth section by
assumption. For the amplifications `S ⊗ 1` and `1 ⊗ S'` the latter is again a pure tensor
`(x, y) ↦ wᵢ x ⊗ vⱼ y`, respectively `(x, y) ↦ uᵢ x ⊗ w'ⱼ y`. A finite sum of rank-one operators
`f ↦ ⟪[σ], f⟫ [τ]` built from smooth sections is an operator of order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul`), so
`T Π_s` is one
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset`),
provided the measure has a smooth density in every chart, which holds for `μ ⊗ ν` since it has a
smooth positive density (`TauCeti.HasSmoothPositiveDensity.prod`), and the Hermitian metric of the
source bundle is smooth, which holds for the tensor product metric of `E ⊠ E₂`
(`IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace`).

## Main results

* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod`:
  `T Π_s` has order `-∞` on `M × N` when `T` sends the `B (i, j)`, `(i, j) ∈ s`, to classes of
  smooth sections.
* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_rTensorCompletion`,
  `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_lTensorCompletion`:
  the truncated amplifications `(S ⊗ 1) Π_s` and `(1 ⊗ S') Π_s` have order `-∞` on `M × N`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (the product of two elliptic operators, and the approximation of operators by finite-rank
  operators built from eigensections).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [∀ x, FiniteDimensional ℂ (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ y, NormedAddCommGroup (F₂ y)]
  [∀ y, InnerProductSpace ℂ (F₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)] [FiberBundle W₂ F₂]
  [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)]

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsFiniteMeasure ν] [ContinuousFiberNorm V₂ E₂] [ContinuousFiberNorm W₂ F₂]

section General

attribute [local instance] prodEuclideanChartedSpace

/-- **Truncations of operators on external tensor products have order `-∞` on `M × N`.** Let `μ`
and `ν` have smooth positive densities, let the Hermitian metrics of `E` and `E₂` be smooth, and
let `b` and `b'` be Hilbert bases of `L²(E, μ)` and `L²(E₂, ν)`, with product basis
`B = b ⊠ b'` of `L²(E ⊠ E₂, μ ⊗ ν)`. Chart `M × N` by `TauCeti.prodEuclideanChartedSpace`. For a
finite set `s` of pairs of indices such that `bᵢ = [uᵢ]` and `b'ⱼ = [vⱼ]` are classes of smooth
sections for every `(i, j) ∈ s`, and a linear map `T : L²(E ⊠ E₂, μ ⊗ ν) → L²(F', μ ⊗ ν)` into the
`L²` sections of any smooth complex bundle `F'` over `M × N`, sending each such `B (i, j)` to the
class of a smooth section `wᵢⱼ` of `F'`, the operator `T ∘ Π_s`, where `Π_s = B.projection s`, is
given on smooth sections of `E ⊠ E₂` by an operator `Q` of order `-∞` from `E ⊠ E₂` to `F'`:
`[Q σ] = T (Π_s [σ])`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] {F' : M × N → Type*}
    [TopologicalSpace (TotalSpace W' F')] [∀ p, NormedAddCommGroup (F' p)]
    [∀ p, NormedSpace ℂ (F' p)] [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
    [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace (n + n₂))] [ContinuousFiberNorm W' F']
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {ι κ : Type*} {b : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)}
    {b' : HilbertBasis κ ℂ (LpSection ℂ V₂ E₂ 2 ν)} (s : Finset (ι × κ))
    {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hu : ∀ p ∈ s, ContMDiffSection.toLp 2 μ (u p.1) = b p.1)
    (hv : ∀ p ∈ s, ContMDiffSection.toLp 2 ν (v p.2) = b' p.2)
    (T : LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 (μ.prod ν) →ₗ[ℂ]
      LpSection ℂ W' F' 2 (μ.prod ν))
    {w : ι × κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); W', F'⟯}
    (hT : ∀ p ∈ s,
      T (LpSection.prodTmul (b p.1) (b' p.2)) = ContMDiffSection.toLp 2 (μ.prod ν) (w p)) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); W', F'⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          T ((b.externalTensor b').projection s (ContMDiffSection.toLp 2 (μ.prod ν) σ)) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- `B (i, j)` is the class of the smooth section `uᵢ ⊠ vⱼ`.
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset
    (fun _ he ↦ (hμ.prod hν).exists_contDiffOn_integral_eq he)
    (IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace hE hE₂)
    (b.externalTensor b') s
    (u := fun p ↦ ((u p.1).externalTensorComplex (v p.2)).prodEuclideanChartedSpace)
    (fun p hp ↦ by
      rw [ContMDiffSection.toLp_eq_prodTmul (u p.1) (v p.2) _ fun _ ↦ by simp,
        HilbertBasis.externalTensor_apply, hu p hp, hv p hp])
    T (fun p hp ↦ by rw [HilbertBasis.externalTensor_apply, hT p hp])

end General

/-- **The truncated amplification `(S ⊗ 1) Π_s` has order `-∞` on `M × N`.** Let `μ` and `ν` have
smooth positive densities, let the Hermitian metrics of `E` and `E₂` be smooth, and let `b` and
`b'` be Hilbert bases of `L²(E, μ)` and `L²(E₂, ν)`. For a bounded operator
`S : L²(E, μ) → L²(F, μ)` and a finite set `s` of pairs of indices such that `bᵢ = [uᵢ]` and
`b'ⱼ = [vⱼ]` are classes of smooth sections and `S bᵢ` is the class of a smooth section `wᵢ` of
`F` for every `(i, j) ∈ s`, as for a smoothing operator, the amplification `S ⊗ 1`, read on
`L²(E ⊠ E₂, μ ⊗ ν)` through the unitary `U` of `TauCeti.LpSection.completedTensorProdEquiv` and
composed with the projection `Π_s` onto the vectors `B (i, j) = [uᵢ ⊠ vⱼ]`, `(i, j) ∈ s`, of the
product basis `B = b ⊠ b'`, is given on smooth sections of `E ⊠ E₂` over `M × N`, charted by
`TauCeti.prodEuclideanChartedSpace`, by an operator `Q` of order `-∞` from `E ⊠ E₂` to `F ⊠ E₂`:
`[Q σ] = U ((S ⊗ 1) (U⁻¹ (Π_s [σ])))`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_rTensorCompletion
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {ι κ : Type*} {b : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)}
    {b' : HilbertBasis κ ℂ (LpSection ℂ V₂ E₂ 2 ν)} (s : Finset (ι × κ))
    {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hu : ∀ p ∈ s, ContMDiffSection.toLp 2 μ (u p.1) = b p.1)
    (hv : ∀ p ∈ s, ContMDiffSection.toLp 2 ν (v p.2) = b' p.2)
    (S : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ)
    {w : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hw : ∀ p ∈ s, S (b p.1) = ContMDiffSection.toLp 2 μ (w p.1)) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂, ExternalTensor ℂ F E₂⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          LpSection.completedTensorProdEquiv (S.rTensorCompletion (LpSection ℂ V₂ E₂ 2 ν)
            (LpSection.completedTensorProdEquiv.symm
              ((b.externalTensor b').projection s (ContMDiffSection.toLp 2 (μ.prod ν) σ)))) := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
  let : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- `S ⊗ 1` sends `B (i, j)` to the class of the smooth section `wᵢ ⊠ vⱼ`.
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod
    hμ hν hE hE₂ s hu hv
    (((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := W) (V := F) (G := V₂)
        (W := E₂) (μ := μ) (ν := ν)).toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
      S.rTensorCompletion (LpSection ℂ V₂ E₂ 2 ν) ∘L
        ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V) (V := E) (G := V₂) (W := E₂)
          (μ := μ) (ν := ν)).symm.toContinuousLinearEquiv : _ →L[ℂ] _)).toLinearMap
    (w := fun p ↦ ((w p.1).externalTensorComplex (v p.2)).prodEuclideanChartedSpace) fun p hp ↦ by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LpSection.completedTensorProdEquiv_symm_prodTmul,
        ContinuousLinearMap.rTensorCompletion_tmul, LpSection.completedTensorProdEquiv_coe_tmul]
      rw [hw p hp, ContMDiffSection.toLp_eq_prodTmul (w p.1) (v p.2) _ fun _ ↦ by simp, hv p hp]

/-- **The truncated amplification `(1 ⊗ S') Π_s` has order `-∞` on `M × N`.** Let `μ` and `ν` have
smooth positive densities, let the Hermitian metrics of `E` and `E₂` be smooth, and let `b` and
`b'` be Hilbert bases of `L²(E, μ)` and `L²(E₂, ν)`. For a bounded operator
`S' : L²(E₂, ν) → L²(F₂, ν)` and a finite set `s` of pairs of indices such that `bᵢ = [uᵢ]` and
`b'ⱼ = [vⱼ]` are classes of smooth sections and `S' b'ⱼ` is the class of a smooth section `w'ⱼ` of
`F₂` for every `(i, j) ∈ s`, the amplification `1 ⊗ S'`, read on `L²(E ⊠ E₂, μ ⊗ ν)` through the
unitary `U` of `TauCeti.LpSection.completedTensorProdEquiv` and composed with the projection `Π_s`
onto the vectors `B (i, j) = [uᵢ ⊠ vⱼ]`, `(i, j) ∈ s`, of the product basis `B = b ⊠ b'`, is given
on smooth sections of `E ⊠ E₂` over `M × N`, charted by `TauCeti.prodEuclideanChartedSpace`, by an
operator `Q` of order `-∞` from `E ⊠ E₂` to `E ⊠ F₂`: `[Q σ] = U ((1 ⊗ S') (U⁻¹ (Π_s [σ])))`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_lTensorCompletion
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {ι κ : Type*} {b : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)}
    {b' : HilbertBasis κ ℂ (LpSection ℂ V₂ E₂ 2 ν)} (s : Finset (ι × κ))
    {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hu : ∀ p ∈ s, ContMDiffSection.toLp 2 μ (u p.1) = b p.1)
    (hv : ∀ p ∈ s, ContMDiffSection.toLp 2 ν (v p.2) = b' p.2)
    (S' : LpSection ℂ V₂ E₂ 2 ν →L[ℂ] LpSection ℂ W₂ F₂ 2 ν)
    {w' : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hw' : ∀ p ∈ s, S' (b' p.2) = ContMDiffSection.toLp 2 ν (w' p.2)) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂, ExternalTensor ℂ E F₂⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          LpSection.completedTensorProdEquiv (S'.lTensorCompletion (LpSection ℂ V E 2 μ)
            (LpSection.completedTensorProdEquiv.symm
              ((b.externalTensor b').projection s (ContMDiffSection.toLp 2 (μ.prod ν) σ)))) := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- `1 ⊗ S'` sends `B (i, j)` to the class of the smooth section `uᵢ ⊠ w'ⱼ`.
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod
    hμ hν hE hE₂ s hu hv
    (((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V) (V := E) (G := W₂)
        (W := F₂) (μ := μ) (ν := ν)).toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
      S'.lTensorCompletion (LpSection ℂ V E 2 μ) ∘L
        ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V) (V := E) (G := V₂) (W := E₂)
          (μ := μ) (ν := ν)).symm.toContinuousLinearEquiv : _ →L[ℂ] _)).toLinearMap
    (w := fun p ↦ ((u p.1).externalTensorComplex (w' p.2)).prodEuclideanChartedSpace) fun p hp ↦ by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LpSection.completedTensorProdEquiv_symm_prodTmul,
        ContinuousLinearMap.lTensorCompletion_tmul, LpSection.completedTensorProdEquiv_coe_tmul]
      rw [hw' p hp, ContMDiffSection.toLp_eq_prodTmul (u p.1) (w' p.2) _ fun _ ↦ by simp, hu p hp]

end TauCeti
