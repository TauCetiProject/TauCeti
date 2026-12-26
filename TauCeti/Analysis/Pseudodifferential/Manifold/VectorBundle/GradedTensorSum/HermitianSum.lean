/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.Domain
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.Equivariant
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.SobolevDomain
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.HermitianSum.PartialOperator
public import TauCeti.MeasureTheory.Function.LpSection.Action.HermitianSum.EquivariantIndex
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Basic

/-!
# The even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` between orthogonal sums of bundles

Let `G` act on a compact manifold `M` and on Hermitian bundles `E` and `F` over `M`, and `H` on a
compact manifold `N` and on Hermitian bundles `E₂` and `F₂` over `N`, preserving smooth positive
measures `μ` and `ν`, acting on the fibres by linear isometries, and mapping smooth sections of `E`
and `E₂` to smooth sections, with strongly continuous representations on the `L²` sections of `E`,
`F`, `E₂` and `F₂`. Let the metrics of `E` and `E₂` be smooth. Let `P : Γ(E) → Γ(F)` be a
`G`-equivariant and `Q : Γ(E₂) → Γ(F₂)` an `H`-equivariant elliptic classical pseudodifferential
operator of order `1`, with elliptic classical formal adjoints `P'` and `Q'`. The even-to-odd block
of the product `D_P ⊗ 1 + Γ ⊗ D_Q` of Atiyah and Singer is the external product block

`K = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]] : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`

(`HilbertBasis.lpSectionExternalProductBlock`), with domain `H¹(M × N)` and equivariant index
`ind_G P ⊠ ind_H Q`. Pseudodifferential operators on `M × N` with the symbols of this block act
between the sections of two bundles, the orthogonal sums

`E ⊠ E₂ ⊕ F ⊠ F₂` and `F ⊠ E₂ ⊕ E ⊠ F₂`

(`TauCeti.HermitianSum`), on which `G × H` acts componentwise. This file reads the block between
these bundles: there is a bounded operator

`T : H¹(M × N; E ⊠ E₂ ⊕ F ⊠ F₂) → L²(F ⊠ E₂ ⊕ E ⊠ F₂)`,

for any chart and frame data of the even bundle whose chart cutoffs add up to `1` and whose frame
cutoffs are `1` over them, given on pairs of pure tensors of smooth sections by the matrix above,
such that `D⁺ : [x] ↦ T x` is a closed operator which commutes with the representations of `G × H`,
is Fredholm on its graph space, and has equivariant index

`ind_{G × H} D⁺ = ind_G P ⊠ ind_H Q`

(`TauCeti.IsSectionClassicalElliptic.exists_hermitianSum_equivariantIndex_eq`). These are the
hypotheses on `T` in
`TauCeti.exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos`.
That theorem uses two different operators between the even and odd bundles: a classical operator,
not necessarily equivariant, close to `T` in operator norm with principal symbol positive relative
to the uncut external product, whose existence it assumes, and an equivariant elliptic classical
operator with the cut-off external product as principal symbol, not assumed close to `T`. It
concludes that the equivariant index of `T` is that of the second operator.

The operator `T` is the one of
`TauCeti.exists_continuousLinearMap_sectionChartSobolevToLpSection_mem_graph_lpSectionExternalProductBlock`
in product charts, carried to the orthogonal sums
(`TauCeti.exists_forall_mem_graph_iff_hermitianSumEquiv`). Since the graph of `K` consists of the
values of that operator
(`TauCeti.IsSectionClassicalElliptic.mem_graph_lpSectionExternalProductBlock_iff`), the operator
`D⁺` is `K` itself, read through the unitaries `L²(E ⊠ E₂ ⊕ F ⊠ F₂) ≃ L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂)`,
which are equivalences of representations
(`TauCeti.IsometricBundleAction.equivariantIndex_eq_of_eq_arrowCongr_hermitianSumEquiv_symm`).

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_hermitianSum_equivariantIndex_eq`: the operator `T`,
  and `ind_{G × H} D⁺ = ind_G P ⊠ ind_H Q` between the orthogonal sums.
* `TauCeti.IsSectionClassicalElliptic.exists_formalAdjoint_hermitianSum_equivariantIndex_eq`: the
  same with the formal adjoints of `P` and `Q` obtained, for Hermitian metrics on all four bundles.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9, pp. 526–530 (the product `D_P ⊗ 1 + Γ ⊗ D_Q` of a `G`-equivariant and an
  `H`-equivariant elliptic operator and its index in `R(G × H)`).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph UniformSpace
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

variable {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsFiniteMeasure ν] {hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν}
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace ℂ (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂]
  [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂]
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
  {e₂ : ι₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)}
  {t₂ : ι₂ → Trivialization V₂ (π V₂ E₂)} [∀ i, MemTrivializationAtlas (t₂ i)]
  {ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet}
  {b₂ : Module.Basis κ₂ ℂ V₂}
  {hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1}
  {hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1}
  {ι₂' κ₂' : Type*} [Fintype ι₂'] [Fintype κ₂']
  {e₂' : ι₂' → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
  {t₂' : ι₂' → Trivialization W₂ (π W₂ F₂)} [∀ j, MemTrivializationAtlas (t₂' j)]
  {χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet}
  {b₂' : Module.Basis κ₂' ℂ W₂}
  {hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1}
  {hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

-- Chart and frame data of the even bundle `E ⊠ E₂ ⊕ F ⊠ F₂` over `M × N`.
variable [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
  [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂)
    (HermitianSum ℂ (ExternalTensor ℂ E E₂) (ExternalTensor ℂ F F₂))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂)
    (HermitianSum ℂ (ExternalTensor ℂ E E₂) (ExternalTensor ℂ F F₂))
    𝓘(ℝ, CoordinateSpace (n + n₂))]
  {ι₀ κ₀ : Type*} [Fintype ι₀] [Fintype κ₀]
  {c₀ : ι₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : ι₀ → Trivialization (ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂)
    (π (ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂)
      (HermitianSum ℂ (ExternalTensor ℂ E E₂) (ExternalTensor ℂ F F₂)))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : ι₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
  {b₀ : Module.Basis κ₀ ℂ (ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂)}
  (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
  (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1)

-- Hilbert bases `v` and `w` of eigenvectors of the Hermitian dilations `D_P` and `D_Q`, with real
-- eigenvalues `λ` and `μ`.
variable {ιv ιw : Type*}
  {v : HilbertBasis ιv ℂ (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))} {lam : ιv → ℝ}
  (hv : ∀ i, ∃ hi : v i ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ P zero_le_one).hermitianDilation.domain,
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      zero_le_one).hermitianDilation ⟨v i, hi⟩ = (lam i : ℂ) • v i)
  {w : HilbertBasis ιw ℂ (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))}
  {mu : ιw → ℝ}
  (hw : ∀ j, ∃ hj : w j ∈ (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂'
      φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q zero_le_one).hermitianDilation.domain,
    (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂
      hχφ₂ Q zero_le_one).hermitianDilation ⟨w j, hj⟩ = (mu j : ℂ) • w j)

include hv hw in
/-- The operator `T : H¹(M × N; E ⊠ E₂ ⊕ F ⊠ F₂) → L²(F ⊠ E₂ ⊕ E ⊠ F₂)` given by the external
product block `K` of `D_P ⊗ 1 + Γ ⊗ D_Q`: read in `L²`, it is `K` carried between the orthogonal
sums of the bundles, and it is given by `[[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]` on pairs of pure
tensors of smooth sections. -/
private theorem exists_forall_mem_graph_lpSectionExternalProductBlock_iff_hermitianSumEquiv
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hP'e : IsSectionClassicalElliptic 1 P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQ'e : IsSectionClassicalElliptic 1 Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) :
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ 1 →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ W V₂ × ProjectiveTensor ℂ V W₂)
          (HermitianSum ℂ (ExternalTensor ℂ F E₂) (ExternalTensor ℂ E F₂)) 2 (μ.prod ν),
      (∀ z w', (z, w') ∈ (v.lpSectionExternalProductBlock w lam mu).graph ↔ ∃ x,
        LpSection.hermitianSumEquiv (sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀
          (hμ.prod hν) hψ₀ hρψ₀ zero_le_one x) = z ∧
          LpSection.hermitianSumEquiv (T x) = w') ∧
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
            ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂,
            HermitianSum ℂ (ExternalTensor ℂ E E₂) (ExternalTensor ℂ F F₂)⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
          (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
        (∀ p, HermitianSum.toProd p (σ p) = ((u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E E₂ p),
          (s p.1 ⊗ₜ[ℂ] s' p.2 : ExternalTensor ℂ F F₂ p))) →
        LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ 1 σ)) =
          WithLp.toLp 2
            (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') -
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ s) (ContMDiffSection.toLp 2 ν (Q' s')),
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')) +
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' s))
                (ContMDiffSection.toLp 2 ν s'))) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- The block on `H¹(M × N; E ⊠ E₂) × H¹(M × N; F ⊠ F₂)`, read in the product charts.
  refine Exists.elim (
  exists_continuousLinearMap_sectionChartSobolevToLpSection_mem_graph_lpSectionExternalProductBlock
      (hm := zero_le_one) (hm₂ := zero_le_one) (r := 1)
      (hc₀ := fun ij : ι × ι₂ ↦ prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
      (ψ₀ := fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
      (T₀ := fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
      (ρ₀ := fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
      (hρ₀ := fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hρ₂ ij.2))
      (b₀ := ProjectiveTensor.basis b b₂)
      (hc₁ := fun ij : ι' × ι₂' ↦ prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
      (ψ₁ := fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
      (T₁ := fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
      (ρ₁ := fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
      (hρ₁ := fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hχ ij.1) (hχ₂ ij.2))
      (b₁ := ProjectiveTensor.basis b' b₂')
      hv hw hP hP' hPP' hQ hQ' hQQ' le_rfl le_rfl
      (sum_cutoffPullback_prodEuclideanCutoff_one_apply he he₂ hψ hψ₂)
      (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ ij.1) (hρψ₂ ij.2))
      (sum_cutoffPullback_prodEuclideanCutoff_one_apply he' he₂' hφ hφ₂)
      (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hχφ ij.1) (hχφ₂ ij.2)))
    fun T hT ↦ ?_
  have hK := hPe.mem_graph_lpSectionExternalProductBlock_iff hv hw hE hP hP' hP'e hPP' hE₂ hQ hQe
    hQ' hQ'e hQQ' T hT.1
  have H := exists_forall_mem_graph_iff_hermitianSumEquiv (he := hc₀) (ψ := ψ₀) (t := T₀) (ρ := ρ₀)
    (hρ := hρ₀) (b := b₀) hψ₀ hρψ₀ zero_le_one T hK
  refine H.elim fun T' h ↦ ⟨T', h.1, fun σ u u' s s' hσ ↦ (h.2 σ).trans ?_⟩
  -- The components of `σ` are `u ⊠ u'` and `s ⊠ s'`.
  rw [hT.2.1 _ u u' fun p ↦ (HermitianSum.fstLinearMap_apply ..).trans (congrArg _ (hσ p)),
    hT.2.2 _ s s' fun p ↦ (HermitianSum.sndLinearMap_apply ..).trans (congrArg _ (hσ p)),
    ← WithLp.toLp_add, Prod.mk_add_mk, ← sub_eq_add_neg]

section Equivariant

open scoped TauCeti.IndependentProd

-- A group `G` acting on `M`, `E` and `F`, and a group `H` acting on `N`, `E₂` and `F₂`, preserving
-- the measures, with strongly continuous representations on the `L²` sections.
variable {G H : Type*} [Group G] [MulAction G M] [TopologicalSpace G] [Group H] [MulAction H N]
  [TopologicalSpace H] {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ} {Φ₂ : IsometricBundleAction ℂ V₂ E₂ H}
  {Ψ₂ : IsometricBundleAction ℂ W₂ F₂ H} {hνH : ∀ h : H, MeasurePreserving (h • ·) ν ν}
  (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
  (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
  (hcE₂ : ∀ f, Continuous fun h ↦ Φ₂.lpSectionRepresentation hνH 2 h f)
  (hcF₂ : ∀ f, Continuous fun h ↦ Ψ₂.lpSectionRepresentation hνH 2 h f)

omit [VectorBundle ℝ (ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂)
    (HermitianSum ℂ (ExternalTensor ℂ E E₂) (ExternalTensor ℂ F F₂))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂)
    (HermitianSum ℂ (ExternalTensor ℂ E E₂) (ExternalTensor ℂ F F₂))
    𝓘(ℝ, CoordinateSpace (n + n₂))] in
include hv hw hcE hcF hcE₂ hcF₂ in
/-- The external product block `K` of `D_P ⊗ 1 + Γ ⊗ D_Q`, carried between the `L²` sections of the
orthogonal sums of the bundles, is closed, equivariant and Fredholm on its graph space, with
equivariant index `ind_G P ⊠ ind_H Q`. -/
private theorem isClosed_and_exists_equivariantIndex_eq_of_eq_arrowCongr
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hP'e : IsSectionClassicalElliptic 1 P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQ'e : IsSectionClassicalElliptic 1 Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν)
    (hΦ₂ : ∀ (h : H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯, ∀ y, v y = Φ₂ h y (u (h⁻¹ • y)))
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      (∀ y, v y = Φ₂ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₂ h y (Q u (h⁻¹ • y)))
    {f : LpSection ℂ (ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂)
        (HermitianSum ℂ (ExternalTensor ℂ E E₂) (ExternalTensor ℂ F F₂)) 2 (μ.prod ν) →ₗ.[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ W V₂ × ProjectiveTensor ℂ V W₂)
        (HermitianSum ℂ (ExternalTensor ℂ F E₂) (ExternalTensor ℂ E F₂)) 2 (μ.prod ν)}
    (hfK : f = (v.lpSectionExternalProductBlock w lam mu).arrowCongr
      LpSection.hermitianSumEquiv.toLinearEquiv.symm
      LpSection.hermitianSumEquiv.toLinearEquiv.symm) :
    f.IsClosed ∧
      ∃ (hf : f.IsEquivariant
          (((Φ.externalTensor Φ₂).hermitianSum (Ψ.externalTensor Ψ₂)).lpSectionRepresentation
            (IndependentProd.measurePreserving_smul hμG hνH) 2)
          (((Ψ.externalTensor Φ₂).hermitianSum (Φ.externalTensor Ψ₂)).lpSectionRepresentation
            (IndependentProd.measurePreserving_smul hμG hνH) 2))
        (hF : (LinearPMap.graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm),
        ∀ hc hc', (LinearPMap.graphSndIntertwiningMap hf).equivariantIndex hF hc hc' =
          contRepRingExternalTensor ℂ G H
            (sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
              zero_le_one Φ Ψ hμG hP hPe hΦ hPG hcE hcF)
            (sectionChartSobolevEquivariantIndex hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂
              b₂' hφ₂ hχφ₂ zero_le_one Φ₂ Ψ₂ hνH hQ hQe hΦ₂ hQH hcE₂ hcF₂) := by
  have hPc := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ zero_le_one hP
  have hQc := hQe.isClosed_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
    t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ zero_le_one hQ
  have hPd := dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ P zero_le_one
  have hQd := dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
    t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q zero_le_one
  have hK := HilbertBasis.isEquivariant_lpSectionExternalProductBlock hPc hPd hQc hQd hv hw
    (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
      hχφ zero_le_one Φ Ψ hμG hP hΦ hPG)
    (hQe.isEquivariant_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
      hχ₂ b₂' hφ₂ hχφ₂ zero_le_one Φ₂ Ψ₂ hνH hQ hΦ₂ hQH)
  have hv' := LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hPd hv
  have hw' := LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hQd hw
  have hKcl := HilbertBasis.isClosed_lpSectionExternalProductBlock hv' hw'
  have hKF := HilbertBasis.isFredholm_graphSnd_lpSectionExternalProductBlock hv' hw'
    (hPe.isFredholm_graphSnd_gradedTensorSum_hermitianDilation hv hw hE hP hP' hP'e hPP' one_pos hE₂
      hQ hQe hQ' hQ'e hQQ' one_pos)
  have hKF' : (LinearPMap.graphSndIntertwiningMap hK).toContinuousLinearMap.IsFredholm := by
    rwa [LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap]
  have hf := IsometricBundleAction.isEquivariant_arrowCongr_hermitianSumEquiv_symm hK
  rw [← hfK] at hf
  -- `f` is the transport of `K` along the continuous linear equivalences `hermitianSumEquiv⁻¹`.
  have hfK' := hfK
  rw [← LinearIsometryEquiv.toLinearEquiv_symm, ← LinearIsometryEquiv.toLinearEquiv_symm,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_toLinearEquiv,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_toLinearEquiv] at hfK'
  have hF : (LinearPMap.graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm := by
    rwa [LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap, hfK',
      LinearPMap.isFredholm_graphSnd_arrowCongr_iff]
  refine ⟨?_, hf, hF, fun hc _ ↦ ?_⟩
  · rwa [hfK', LinearPMap.isClosed_arrowCongr_iff]
  -- Strong continuity of the representations on the `L²` sections of the external tensors.
  have hEE₂ := IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
    Φ Φ₂ hcE hcE₂
  have hFF₂ := IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
    Ψ Ψ₂ hcF hcF₂
  have hFE₂ := IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
    Ψ Φ₂ hcF hcE₂
  have hEF₂ := IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
    Φ Ψ₂ hcE hcF₂
  exact (IsometricBundleAction.equivariantIndex_eq_of_eq_arrowCongr_hermitianSumEquiv_symm hK hKF'
    (LinearPMap.continuous_graphSpaceRepresentation_apply hK
      (ContRepresentation.continuous_withLpProd_apply hEE₂ hFF₂)
      (ContRepresentation.continuous_withLpProd_apply hFE₂ hEF₂))
    hFE₂ hEF₂ hfK hf hF hc).trans
    (hPe.equivariantIndex_graphSndIntertwiningMap_lpSectionExternalProductBlock hv hw hcE hcF hcE₂
      hcF₂ hE hP hP' hP'e hPP' one_pos hΦ hPG hE₂ hQ hQe hQ' hQ'e hQQ' one_pos hΦ₂ hQH hK hKF')

include hcE hcF hcE₂ hcF₂ in
/-- **The even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` between orthogonal sums of bundles.** Let `E` and
`E₂` carry smooth Hermitian metrics. Let `P : Γ(E) → Γ(F)` be a `G`-equivariant elliptic classical
pseudodifferential operator of order `1` with an elliptic classical formal adjoint `P'`, and
`Q : Γ(E₂) → Γ(F₂)` an `H`-equivariant one with an elliptic classical formal adjoint `Q'`, for
actions by fibrewise isometries preserving the measures and mapping smooth sections of `E` and `E₂`
to smooth sections, with strongly continuous representations on the `L²` sections. Read the sections
of `E ⊠ E₂ ⊕ F ⊠ F₂` with chart and frame data of `M × N` whose cutoffs add up to `1` and whose
frame cutoffs are `1` over them. Then there is a bounded operator

`T : H¹(M × N; E ⊠ E₂ ⊕ F ⊠ F₂) → L²(F ⊠ E₂ ⊕ E ⊠ F₂)`

with the following properties.

* It is the even-to-odd block of the product: it sends the class of the section
  `(u ⊠ u', s ⊠ s')` to `(P u ⊠ u' - s ⊠ Q' s', u ⊠ Q u' + P' s ⊠ s')`.
* The partial operator `D⁺ : [x] ↦ T x` between the `L²` sections, with domain `H¹(M × N)`, is
  closed, commutes with the representations of `G × H`, and is Fredholm on its graph space.
* Its equivariant index, for any proofs of the strong continuity of the representations, is

`ind_{G × H} D⁺ = ind_G P ⊠ ind_H Q`

in the representation ring of `G × H`. -/
theorem IsSectionClassicalElliptic.exists_hermitianSum_equivariantIndex_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hP'e : IsSectionClassicalElliptic 1 P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQ'e : IsSectionClassicalElliptic 1 Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν)
    (hΦ₂ : ∀ (h : H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯, ∀ y, v y = Φ₂ h y (u (h⁻¹ • y)))
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      (∀ y, v y = Φ₂ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₂ h y (Q u (h⁻¹ • y))) :
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ 1 →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ W V₂ × ProjectiveTensor ℂ V W₂)
          (HermitianSum ℂ (ExternalTensor ℂ F E₂) (ExternalTensor ℂ E F₂)) 2 (μ.prod ν),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
            ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂,
            HermitianSum ℂ (ExternalTensor ℂ E E₂) (ExternalTensor ℂ F F₂)⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
          (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
        (∀ p, HermitianSum.toProd p (σ p) = ((u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E E₂ p),
          (s p.1 ⊗ₜ[ℂ] s' p.2 : ExternalTensor ℂ F F₂ p))) →
        LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ 1 σ)) =
          WithLp.toLp 2
            (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') -
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ s) (ContMDiffSection.toLp 2 ν (Q' s')),
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')) +
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' s))
                (ContMDiffSection.toLp 2 ν s'))) ∧
      ((sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
          zero_le_one).toLinearMap.domainOperator T.toLinearMap
        (sectionChartSobolevToLpSection_injective hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
          zero_le_one)).IsClosed ∧
      ∃ (hf : ((sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
          zero_le_one).toLinearMap.domainOperator T.toLinearMap
        (sectionChartSobolevToLpSection_injective hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
          zero_le_one)).IsEquivariant
          (((Φ.externalTensor Φ₂).hermitianSum (Ψ.externalTensor Ψ₂)).lpSectionRepresentation
            (IndependentProd.measurePreserving_smul hμG hνH) 2)
          (((Ψ.externalTensor Φ₂).hermitianSum (Φ.externalTensor Ψ₂)).lpSectionRepresentation
            (IndependentProd.measurePreserving_smul hμG hνH) 2))
        (hF : (LinearPMap.graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm),
        ∀ hc hc', (LinearPMap.graphSndIntertwiningMap hf).equivariantIndex hF hc hc' =
          contRepRingExternalTensor ℂ G H
            (sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
              zero_le_one Φ Ψ hμG hP hPe hΦ hPG hcE hcF)
            (sectionChartSobolevEquivariantIndex hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂
              b₂' hφ₂ hχφ₂ zero_le_one Φ₂ Ψ₂ hνH hQ hQe hΦ₂ hQH hcE₂ hcF₂) := by
  -- Hilbert bases of eigenvectors of the Hermitian dilations of the realizations.
  obtain ⟨ιv, v, _, _, lam, hv, -⟩ :=
    hPe.exists_hilbertBasis_hermitianDilation_sectionChartSobolevRealization_toLp_eq hμ he ψ t ρ hρ
      b hψ hρψ he' φ t' χ hχ b' hφ hχφ hE hP hP' hP'e hPP' one_pos
  obtain ⟨ιw, w, _, _, mu, hw, -⟩ :=
    hQe.exists_hilbertBasis_hermitianDilation_sectionChartSobolevRealization_toLp_eq hν he₂ ψ₂ t₂
      ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQ' hQ'e hQQ' one_pos
  replace hv := fun k ↦ (hv k).1
  replace hw := fun k ↦ (hw k).1
  have H := exists_forall_mem_graph_lpSectionExternalProductBlock_iff_hermitianSumEquiv hψ₀ hρψ₀ hv
    hw (hc₀ := hc₀) (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e
      hQQ'
  exact H.elim fun T h ↦ ⟨T, h.2, isClosed_and_exists_equivariantIndex_eq_of_eq_arrowCongr hv hw hcE
    hcF hcE₂ hcF₂ hE hP hPe hP' hP'e hPP' hΦ hPG hE₂ hQ hQe hQ' hQ'e hQQ' hΦ₂ hQH
    (LinearMap.domainOperator_eq_arrowCongr _ _ _ _ _ h.1)⟩


include hcE hcF hcE₂ hcF₂ in
/-- **The even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` for the formal adjoints of `P` and `Q`.** This is
`TauCeti.IsSectionClassicalElliptic.exists_hermitianSum_equivariantIndex_eq` when `F` and `F₂` also
carry smooth Hermitian metrics, with the formal adjoints `P'` and `Q'` of `P` and `Q` for the
metrics obtained rather than assumed: they exist and are elliptic classical operators of order `1`
(`TauCeti.IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_forall_integral_inner_eq`).
-/
theorem IsSectionClassicalElliptic.exists_formalAdjoint_hermitianSum_equivariantIndex_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hF₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₂ F₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
    (hΦ₂ : ∀ (h : H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯, ∀ y, v y = Φ₂ h y (u (h⁻¹ • y)))
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      (∀ y, v y = Φ₂ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₂ h y (Q u (h⁻¹ • y))) :
    ∃ (P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      (∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) ∧
      (∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) ∧
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ 1 →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ W V₂ × ProjectiveTensor ℂ V W₂)
          (HermitianSum ℂ (ExternalTensor ℂ F E₂) (ExternalTensor ℂ E F₂)) 2 (μ.prod ν),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
            ProjectiveTensor ℂ V V₂ × ProjectiveTensor ℂ W W₂,
            HermitianSum ℂ (ExternalTensor ℂ E E₂) (ExternalTensor ℂ F F₂)⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
          (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
        (∀ p, HermitianSum.toProd p (σ p) = ((u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E E₂ p),
          (s p.1 ⊗ₜ[ℂ] s' p.2 : ExternalTensor ℂ F F₂ p))) →
        LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ 1 σ)) =
          WithLp.toLp 2
            (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') -
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ s) (ContMDiffSection.toLp 2 ν (Q' s')),
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')) +
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' s))
                (ContMDiffSection.toLp 2 ν s'))) ∧
      ((sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
          zero_le_one).toLinearMap.domainOperator T.toLinearMap
        (sectionChartSobolevToLpSection_injective hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
          zero_le_one)).IsClosed ∧
      ∃ (hf : ((sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
          zero_le_one).toLinearMap.domainOperator T.toLinearMap
        (sectionChartSobolevToLpSection_injective hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
          zero_le_one)).IsEquivariant
          (((Φ.externalTensor Φ₂).hermitianSum (Ψ.externalTensor Ψ₂)).lpSectionRepresentation
            (IndependentProd.measurePreserving_smul hμG hνH) 2)
          (((Ψ.externalTensor Φ₂).hermitianSum (Φ.externalTensor Ψ₂)).lpSectionRepresentation
            (IndependentProd.measurePreserving_smul hμG hνH) 2))
        (hF : (LinearPMap.graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm),
        ∀ hc hc', (LinearPMap.graphSndIntertwiningMap hf).equivariantIndex hF hc hc' =
          contRepRingExternalTensor ℂ G H
            (sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
              zero_le_one Φ Ψ hμG hP hPe hΦ hPG hcE hcF)
            (sectionChartSobolevEquivariantIndex hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂
              b₂' hφ₂ hχφ₂ zero_le_one Φ₂ Ψ₂ hνH hQ hQe hΦ₂ hQH hcE₂ hcF₂) := by
  obtain ⟨P', hP', hP'e, hPP'⟩ :=
    hPe.exists_isSectionClassicalElliptic_forall_integral_inner_eq hμ hE hF hP
  obtain ⟨Q', hQ', hQ'e, hQQ'⟩ :=
    hQe.exists_isSectionClassicalElliptic_forall_integral_inner_eq hν hE₂ hF₂ hQ
  exact ⟨P', Q', hPP', hQQ', hPe.exists_hermitianSum_equivariantIndex_eq hψ₀ hρψ₀ hcE hcF hcE₂ hcF₂
    hE hP hP' hP'e hPP' hΦ hPG hE₂ hQ hQe hQ' hQ'e hQQ' hΦ₂ hQH⟩

end Equivariant

end TauCeti
