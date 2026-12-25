/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum
import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.GradedTensorSum.Kernel

/-!
# Kernel and cokernel of the external product block of two elliptic operators

Let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators of
positive orders between Hermitian bundles over compact manifolds `M` and `N`, with elliptic
classical formal adjoints `P'` and `Q'`. The even-to-odd block of `D = D_P ⊗ 1 + Γ ⊗ D_Q`, read on
the `L²` sections of the external tensor products over `M × N`, is an operator

`K : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`,

`K (u₀ ⊠ v₀, u₁ ⊠ v₁) = (P u₀ ⊠ v₀ - u₁ ⊠ Q' v₁, u₀ ⊠ Q v₀ + P' u₁ ⊠ v₁)`

(`HilbertBasis.lpSectionExternalProductBlock`, see
`TauCeti.prodTmul_toLp_mem_graph_lpSectionExternalProductBlock`). This file computes its kernel and
its cokernel. Write `coker P = Γ(F) ⧸ P Γ(E)` and `coker Q = Γ(F₂) ⧸ Q Γ(E₂)` for the cokernels on
smooth sections. Then

`ker K ≃ (ker P ⊗ ker Q) ⊕ (coker P ⊗ coker Q)`,

`coker K ≃ (coker P ⊗ ker Q) ⊕ (ker P ⊗ coker Q)`.

Both are explicit. The inverse of the first sends `u₀ ⊗ v₀` to `(u₀ ⊠ v₀, 0)` and `[u₁] ⊗ [v₁]`
to `(0, u₁ ⊠ v₁)`, where `u₁` and `v₁` are the representatives with `P' u₁ = 0` and `Q' v₁ = 0`.
The inverse of the second sends `[f] ⊗ v₀` to the class of `(f ⊠ v₀, 0)` and `u₀ ⊗ [g]` to the
class of `(0, u₀ ⊠ g)`, for all smooth sections `f` of `F` and `g` of `F₂`. Subtracting dimensions
gives `dim ker K - dim coker K = (dim ker P - dim coker P) (dim ker Q - dim coker Q)`.

The cokernel of `K` is identified with the kernel of `K†` because `K` has closed range
(`LinearPMap.cokerEquivKerAdjoint`), and `coker P` with `ker P'` by the decomposition
`Γ(F) = P Γ(E) ⊕ ker P'` (`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`).

## Main results

All are in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `kerLpSectionExternalProductBlockEquiv`: `ker K` is `(ker P ⊗ ker Q) × (ker P' ⊗ ker Q')`.
* `kerAdjointLpSectionExternalProductBlockEquiv`: `ker K†` is
  `(ker P' ⊗ ker Q) × (ker P ⊗ ker Q')`.
* `isClosed_range_lpSectionExternalProductBlock`: `K` has closed range.
* `kerLpSectionExternalProductBlockEquivTensorCoker`: `ker K` is
  `(ker P ⊗ ker Q) × (coker P ⊗ coker Q)`.
* `cokerLpSectionExternalProductBlockEquiv`: `coker K` is
  `(coker P ⊗ ker Q) × (ker P ⊗ coker Q)`, and
  `cokerLpSectionExternalProductBlockEquiv_symm_apply_mk_tmul` is the formula for its inverse.
* `finrank_ker_lpSectionExternalProductBlock` and `finrank_coker_lpSectionExternalProductBlock`: the
  dimensions of `ker K` and `coker K`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9, pp. 526–530, for the operator `D` and the multiplicativity of its index, and §6,
  pp. 517–519, for the cokernel of an elliptic operator as the kernel of its adjoint.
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
  {m : ℝ} {hm : 0 ≤ m}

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
  {m₂ : ℝ} {hm₂ : 0 ≤ m₂}

-- Hilbert bases `v` and `w` of eigenvectors of the Hermitian dilations `D_P` and `D_Q`, with real
-- eigenvalues `λ` and `μ`.
variable {ιv ιw : Type*}
  {v : HilbertBasis ιv ℂ (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))} {lam : ιv → ℝ}
  (hv : ∀ i, ∃ hi : v i ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ P hm).hermitianDilation.domain,
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation ⟨v i, hi⟩ = (lam i : ℂ) • v i)
  {w : HilbertBasis ιw ℂ (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))}
  {mu : ιw → ℝ}
  (hw : ∀ j, ∃ hj : w j ∈ (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂'
      φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂).hermitianDilation.domain,
    (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂
      hχφ₂ Q hm₂).hermitianDilation ⟨w j, hj⟩ = (mu j : ℂ) • w j)

variable [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
  [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
  (hP'e : IsSectionClassicalElliptic m P')
  (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
  (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
  (hF₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F₂ x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₂ F₂)
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
  (hQe : IsSectionClassicalElliptic m₂ Q)
  (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
  (hQ'e : IsSectionClassicalElliptic m₂ Q')
  (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂)

namespace IsSectionClassicalElliptic

/-- **The kernel of the external product block of two elliptic operators.** Let `P : Γ(E) → Γ(F)`
and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators of positive orders with
elliptic classical formal adjoints `P'` and `Q'`. The kernel of the external product block
`K : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)` is `(ker P ⊗ ker Q) × (ker P' ⊗ ker Q')`,
the kernels being taken on smooth sections: it consists of the pairs of sums of pointwise tensors
`u₀ ⊠ v₀` and `u₁ ⊠ v₁` of smooth solutions
(`coe_kerLpSectionExternalProductBlockEquiv_symm_apply`). -/
def kerLpSectionExternalProductBlockEquiv :
    (v.lpSectionExternalProductBlock w lam mu).ker ≃ₗ[ℂ]
      ((LinearMap.ker P ⊗[ℂ] LinearMap.ker Q) × (LinearMap.ker P' ⊗[ℂ] LinearMap.ker Q')) :=
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ
    hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hP' hP'e hPP' hm₀).finiteDimensional_ker
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂
    b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQe hQ' hQ'e hQQ'
    hm₂₀).finiteDimensional_ker
  (HilbertBasis.kerLpSectionExternalProductBlockEquiv
      (hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        hm hP)
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm)
      (hQe.isClosed_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ)
      (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hv hw).trans
    ((TensorProduct.congr
      (hPe.kerSectionChartSobolevRealizationEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        hP hm)
      (hQe.kerSectionChartSobolevRealizationEquiv hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ hQ hm₂)).prodCongr
    (TensorProduct.congr
      (hP'e.kerAdjointSectionChartSobolevRealizationEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
        hφ hχφ hE hP hP' hPP' hm)
      (hQ'e.kerAdjointSectionChartSobolevRealizationEquiv hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
        t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQ' hQQ' hm₂)))

/-- The inverse of `kerLpSectionExternalProductBlockEquiv` takes the classes in `L²` of the smooth
solutions in the components of `p`, and reads the resulting elements of `L²(E) ⊗ L²(E₂)` and
`L²(F) ⊗ L²(F₂)` as `L²` sections over `M × N` through
`TauCeti.LpSection.completedTensorProdEquiv`. So `(u₀ ⊗ v₀, u₁ ⊗ v₁)` goes to the classes in `L²`
of the pointwise tensors `(u₀ ⊠ v₀, u₁ ⊠ v₁)`. -/
@[simp]
theorem coe_kerLpSectionExternalProductBlockEquiv_symm_apply
    (p : (LinearMap.ker P ⊗[ℂ] LinearMap.ker Q) × (LinearMap.ker P' ⊗[ℂ] LinearMap.ker Q')) :
    ((hPe.kerLpSectionExternalProductBlockEquiv hv hw hE hP hP' hP'e hPP' hm₀ hE₂ hQ hQe hQ' hQ'e
        hQQ' hm₂₀).symm p :
      WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 (μ.prod ν) ×
        LpSection ℂ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) 2 (μ.prod ν))) =
      WithLp.toLp 2
        (LpSection.completedTensorProdEquiv ((TensorProduct.map
            ((ContMDiffSection.toLp 2 μ).comp (LinearMap.ker P).subtype)
            ((ContMDiffSection.toLp 2 ν).comp (LinearMap.ker Q).subtype) p.1 :
              LpSection ℂ V E 2 μ ⊗[ℂ] LpSection ℂ V₂ E₂ 2 ν) :
            Completion (LpSection ℂ V E 2 μ ⊗[ℂ] LpSection ℂ V₂ E₂ 2 ν)),
          LpSection.completedTensorProdEquiv ((TensorProduct.map
            ((ContMDiffSection.toLp 2 μ).comp (LinearMap.ker P').subtype)
            ((ContMDiffSection.toLp 2 ν).comp (LinearMap.ker Q').subtype) p.2 :
              LpSection ℂ W F 2 μ ⊗[ℂ] LpSection ℂ W₂ F₂ 2 ν) :
            Completion (LpSection ℂ W F 2 μ ⊗[ℂ] LpSection ℂ W₂ F₂ 2 ν))) := by
  obtain ⟨p₁, p₂⟩ := p
  simp only [kerLpSectionExternalProductBlockEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    TensorProduct.congr_symm, HilbertBasis.coe_kerLpSectionExternalProductBlockEquiv_symm_apply]
  -- In each component, compare two linear maps out of a tensor product on pure tensors.
  congr 4 <;> rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply] <;>
    exact LinearMap.congr_fun (TensorProduct.ext' fun _ _ ↦ by simp) _

/-- **The kernel of the adjoint of the external product block of two elliptic operators.** Under the
hypotheses of `TauCeti.IsSectionClassicalElliptic.kerLpSectionExternalProductBlockEquiv`, the kernel
of `K†` is `(ker P' ⊗ ker Q) × (ker P ⊗ ker Q')`, the kernels being taken on smooth sections: it
consists of the pairs of sums of pointwise tensors `u₁ ⊠ v₀` and `u₀ ⊠ v₁` of smooth solutions
(`coe_kerAdjointLpSectionExternalProductBlockEquiv_symm_apply`). -/
def kerAdjointLpSectionExternalProductBlockEquiv :
    (v.lpSectionExternalProductBlock w lam mu)†.ker ≃ₗ[ℂ]
      ((LinearMap.ker P' ⊗[ℂ] LinearMap.ker Q) × (LinearMap.ker P ⊗[ℂ] LinearMap.ker Q')) :=
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ
    hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hP' hP'e hPP' hm₀).finiteDimensional_ker
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂
    b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQe hQ' hQ'e hQQ'
    hm₂₀).finiteDimensional_ker
  (HilbertBasis.kerAdjointLpSectionExternalProductBlockEquiv
      (hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        hm hP)
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm)
      (hQe.isClosed_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ)
      (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hv hw).trans
    ((TensorProduct.congr
      (hP'e.kerAdjointSectionChartSobolevRealizationEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
        hφ hχφ hE hP hP' hPP' hm)
      (hQe.kerSectionChartSobolevRealizationEquiv hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ hQ hm₂)).prodCongr
    (TensorProduct.congr
      (hPe.kerSectionChartSobolevRealizationEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        hP hm)
      (hQ'e.kerAdjointSectionChartSobolevRealizationEquiv hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
        t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQ' hQQ' hm₂)))

/-- The inverse of `kerAdjointLpSectionExternalProductBlockEquiv` takes the classes in `L²` of the
smooth solutions in the components of `p`, and reads the resulting elements of `L²(F) ⊗ L²(E₂)` and
`L²(E) ⊗ L²(F₂)` as `L²` sections over `M × N` through
`TauCeti.LpSection.completedTensorProdEquiv`. So `(u₁ ⊗ v₀, u₀ ⊗ v₁)` goes to the classes in `L²`
of the pointwise tensors `(u₁ ⊠ v₀, u₀ ⊠ v₁)`. -/
@[simp]
theorem coe_kerAdjointLpSectionExternalProductBlockEquiv_symm_apply
    (p : (LinearMap.ker P' ⊗[ℂ] LinearMap.ker Q) × (LinearMap.ker P ⊗[ℂ] LinearMap.ker Q')) :
    ((hPe.kerAdjointLpSectionExternalProductBlockEquiv hv hw hE hP hP' hP'e hPP' hm₀ hE₂ hQ hQe hQ'
        hQ'e hQQ' hm₂₀).symm p :
      WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν))) =
      WithLp.toLp 2
        (LpSection.completedTensorProdEquiv ((TensorProduct.map
            ((ContMDiffSection.toLp 2 μ).comp (LinearMap.ker P').subtype)
            ((ContMDiffSection.toLp 2 ν).comp (LinearMap.ker Q).subtype) p.1 :
              LpSection ℂ W F 2 μ ⊗[ℂ] LpSection ℂ V₂ E₂ 2 ν) :
            Completion (LpSection ℂ W F 2 μ ⊗[ℂ] LpSection ℂ V₂ E₂ 2 ν)),
          LpSection.completedTensorProdEquiv ((TensorProduct.map
            ((ContMDiffSection.toLp 2 μ).comp (LinearMap.ker P).subtype)
            ((ContMDiffSection.toLp 2 ν).comp (LinearMap.ker Q').subtype) p.2 :
              LpSection ℂ V E 2 μ ⊗[ℂ] LpSection ℂ W₂ F₂ 2 ν) :
            Completion (LpSection ℂ V E 2 μ ⊗[ℂ] LpSection ℂ W₂ F₂ 2 ν))) := by
  obtain ⟨p₁, p₂⟩ := p
  simp only [kerAdjointLpSectionExternalProductBlockEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    TensorProduct.congr_symm,
    HilbertBasis.coe_kerAdjointLpSectionExternalProductBlockEquiv_symm_apply]
  -- In each component, compare two linear maps out of a tensor product on pure tensors.
  congr 4 <;> rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply] <;>
    exact LinearMap.congr_fun (TensorProduct.ext' fun _ _ ↦ by simp) _

include hv hw hE hP hPe hP' hP'e hPP' hm₀ hE₂ hQ hQe hQ' hQ'e hQQ' hm₂₀ in
/-- The external product block `K` of two elliptic operators of positive orders has closed range in
`L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`. -/
theorem isClosed_range_lpSectionExternalProductBlock :
    IsClosed (LinearMap.range (v.lpSectionExternalProductBlock w lam mu).toFun :
      Set (WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)))) := by
  rw [← LinearPMap.range_graphSnd]
  exact (HilbertBasis.isFredholm_graphSnd_lpSectionExternalProductBlock
    (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P hm) hv)
    (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
      (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
        hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hw)
    (hPe.isFredholm_graphSnd_gradedTensorSum_hermitianDilation hv hw hE hP hP' hP'e hPP' hm₀ hE₂
      hQ hQe hQ' hQ'e hQQ' hm₂₀)).isClosed_range

/-- **The kernel of the external product block in terms of kernels and cokernels.** Let `P` and `Q`
be elliptic classical pseudodifferential operators of positive orders, between bundles with smooth
Hermitian metrics, with elliptic classical formal adjoints. The kernel of the external product
block `K` is `(ker P ⊗ ker Q) × (coker P ⊗ coker Q)`, where `coker P = Γ(F) ⧸ P Γ(E)` and
`coker Q = Γ(F₂) ⧸ Q Γ(E₂)` are the cokernels on smooth sections. The classes in `coker P` and
`coker Q` are represented by smooth solutions `u₁` of `P' u₁ = 0` and `v₁` of `Q' v₁ = 0`, and
`[u₁] ⊗ [v₁]` corresponds to `u₁ ⊠ v₁`
(`coe_kerLpSectionExternalProductBlockEquivTensorCoker_symm_apply_tmul`). -/
def kerLpSectionExternalProductBlockEquivTensorCoker :
    (v.lpSectionExternalProductBlock w lam mu).ker ≃ₗ[ℂ]
      ((LinearMap.ker P ⊗[ℂ] LinearMap.ker Q) ×
        ((Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) ⊗[ℂ]
          (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ ⧸ LinearMap.range Q))) :=
  (hPe.kerLpSectionExternalProductBlockEquiv hv hw hE hP hP' hP'e hPP' hm₀ hE₂ hQ hQe hQ' hQ'e
      hQQ' hm₂₀).trans
    ((LinearEquiv.refl ℂ _).prodCongr (TensorProduct.congr
      (Submodule.quotientEquivOfIsCompl _ _ (hPe.isCompl_range_ker hμ hE hF hP hPP')).symm
      (Submodule.quotientEquivOfIsCompl _ _ (hQe.isCompl_range_ker hν hE₂ hF₂ hQ hQQ')).symm))

/-- The inverse of `kerLpSectionExternalProductBlockEquivTensorCoker` sends
`(u₀ ⊗ v₀, [u₁] ⊗ [v₁])`, for smooth solutions `u₁` and `v₁` of `P' u₁ = 0` and `Q' v₁ = 0`, to the
classes in `L²` of `(u₀ ⊠ v₀, u₁ ⊠ v₁)`. -/
@[simp]
theorem coe_kerLpSectionExternalProductBlockEquivTensorCoker_symm_apply_tmul
    (u₀ : LinearMap.ker P) (v₀ : LinearMap.ker Q) (u₁ : LinearMap.ker P')
    (v₁ : LinearMap.ker Q') :
    ((hPe.kerLpSectionExternalProductBlockEquivTensorCoker hv hw hE hF hP hP' hP'e hPP' hm₀ hE₂ hF₂
        hQ hQe hQ' hQ'e hQQ' hm₂₀).symm
        (u₀ ⊗ₜ v₀, Submodule.Quotient.mk u₁.val ⊗ₜ Submodule.Quotient.mk v₁.val) :
      WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 (μ.prod ν) ×
        LpSection ℂ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) 2 (μ.prod ν))) =
      WithLp.toLp 2
        (LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀.val) (ContMDiffSection.toLp 2 ν v₀.val),
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₁.val)
            (ContMDiffSection.toLp 2 ν v₁.val)) := by
  simp only [kerLpSectionExternalProductBlockEquivTensorCoker, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    TensorProduct.congr_symm, TensorProduct.congr_tmul, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, LinearEquiv.symm_symm]
  rw [Submodule.quotientEquivOfIsCompl_apply_mk_right,
    Submodule.quotientEquivOfIsCompl_apply_mk_right]
  simp

/-- **The cokernel of the external product block in terms of kernels and cokernels.** Let `P` and
`Q` be elliptic classical pseudodifferential operators of positive orders, between bundles with
smooth Hermitian metrics, with elliptic classical formal adjoints. The cokernel of the external
product block `K : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)` is
`(coker P ⊗ ker Q) × (ker P ⊗ coker Q)`, where `coker P = Γ(F) ⧸ P Γ(E)` and
`coker Q = Γ(F₂) ⧸ Q Γ(E₂)` are the cokernels on smooth sections. The inverse sends
`([f] ⊗ v₀, u₀ ⊗ [g])`, for arbitrary smooth sections `f` and `g`, to the class of
`(f ⊠ v₀, u₀ ⊠ g)`
(`TauCeti.IsSectionClassicalElliptic.cokerLpSectionExternalProductBlockEquiv_symm_apply_mk_tmul`).
-/
def cokerLpSectionExternalProductBlockEquiv :
    (WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
        LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)) ⧸
      LinearMap.range (v.lpSectionExternalProductBlock w lam mu).toFun) ≃ₗ[ℂ]
      ((Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) ⊗[ℂ] LinearMap.ker Q) ×
        (LinearMap.ker P ⊗[ℂ] (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ ⧸ LinearMap.range Q)) :=
  (LinearPMap.cokerEquivKerAdjoint (T := v.lpSectionExternalProductBlock w lam mu)
    (HilbertBasis.dense_lpSectionExternalProductBlock_domain
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
          hχφ P hm) hv)
      (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
        (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂'
          χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hw))
    (hPe.isClosed_range_lpSectionExternalProductBlock hv hw hE hP hP' hP'e hPP' hm₀ hE₂ hQ hQe hQ'
      hQ'e hQQ' hm₂₀)).toLinearEquiv.trans
  ((hPe.kerAdjointLpSectionExternalProductBlockEquiv hv hw hE hP hP' hP'e hPP' hm₀ hE₂ hQ hQe hQ'
      hQ'e hQQ' hm₂₀).trans
    ((TensorProduct.congr (Submodule.quotientEquivOfIsCompl _ _
        (hPe.isCompl_range_ker hμ hE hF hP hPP')).symm (LinearEquiv.refl ℂ _)).prodCongr
      (TensorProduct.congr (LinearEquiv.refl ℂ _) (Submodule.quotientEquivOfIsCompl _ _
        (hQe.isCompl_range_ker hν hE₂ hF₂ hQ hQQ')).symm)))

/-- The formula for the inverse of `cokerLpSectionExternalProductBlockEquiv` on classes of smooth
solutions of `P' u₁ = 0` and `Q' v₁ = 0`. -/
private theorem cokerLpSectionExternalProductBlockEquiv_symm_apply_mk_ker_tmul
    (u₁ : LinearMap.ker P') (v₀ : LinearMap.ker Q) (u₀ : LinearMap.ker P)
    (v₁ : LinearMap.ker Q') :
    (hPe.cokerLpSectionExternalProductBlockEquiv hv hw hE hF hP hP' hP'e hPP' hm₀ hE₂ hF₂ hQ hQe
        hQ' hQ'e hQQ' hm₂₀).symm
        (Submodule.Quotient.mk u₁.val ⊗ₜ v₀, u₀ ⊗ₜ Submodule.Quotient.mk v₁.val) =
      Submodule.Quotient.mk (WithLp.toLp 2
        (LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₁.val) (ContMDiffSection.toLp 2 ν v₀.val),
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀.val)
            (ContMDiffSection.toLp 2 ν v₁.val))) := by
  simp only [cokerLpSectionExternalProductBlockEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    TensorProduct.congr_symm, TensorProduct.congr_tmul, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, LinearEquiv.symm_symm]
  rw [Submodule.quotientEquivOfIsCompl_apply_mk_right,
    Submodule.quotientEquivOfIsCompl_apply_mk_right]
  exact (LinearPMap.cokerEquivKerAdjoint_symm_apply _ _ _).trans (congrArg _ (by simp))

include hv hw hP hP' hPP' hQ hQ' hQQ' in
/-- For `Q v₀ = 0` and `P u₀ = 0`, the pair `(P a ⊠ v₀, u₀ ⊠ Q c)` is the image under `K` of
`(a ⊠ v₀ + u₀ ⊠ c, 0)`. -/
private theorem toLp_prodTmul_mem_range_lpSectionExternalProductBlock
    (a : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v₀ : LinearMap.ker Q) (u₀ : LinearMap.ker P)
    (c : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) :
    WithLp.toLp 2
        (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P a)) (ContMDiffSection.toLp 2 ν v₀.val),
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀.val)
            (ContMDiffSection.toLp 2 ν (Q c))) ∈
      LinearMap.range (v.lpSectionExternalProductBlock w lam mu).toFun := by
  have h₁ := prodTmul_toLp_mem_graph_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ'
    a 0 v₀.val 0
  have h₂ := prodTmul_toLp_mem_graph_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ'
    u₀.val 0 c 0
  obtain ⟨x, -, hx⟩ := LinearPMap.mem_graph_iff _ |>.1 (add_mem h₁ h₂)
  refine ⟨x, hx.trans ?_⟩
  simp [LinearMap.mem_ker.1 v₀.property, LinearMap.mem_ker.1 u₀.property, ← WithLp.toLp_add]

/-- The inverse of `cokerLpSectionExternalProductBlockEquiv` sends `([f] ⊗ v₀, u₀ ⊗ [g])` to the
class of `(f ⊠ v₀, u₀ ⊠ g)`, for all smooth sections `f` of `F` and `g` of `F₂`. The formula
involves neither the formal adjoints nor the metrics. -/
@[simp]
theorem cokerLpSectionExternalProductBlockEquiv_symm_apply_mk_tmul
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (v₀ : LinearMap.ker Q) (u₀ : LinearMap.ker P)
    (g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    (hPe.cokerLpSectionExternalProductBlockEquiv hv hw hE hF hP hP' hP'e hPP' hm₀ hE₂ hF₂ hQ hQe
        hQ' hQ'e hQQ' hm₂₀).symm
        (Submodule.Quotient.mk f ⊗ₜ v₀, u₀ ⊗ₜ Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (WithLp.toLp 2
        (LpSection.prodTmul (ContMDiffSection.toLp 2 μ f) (ContMDiffSection.toLp 2 ν v₀.val),
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀.val)
            (ContMDiffSection.toLp 2 ν g))) := by
  -- Split `f` and `g` into a vector of the range and a kernel vector of the formal adjoint.
  obtain ⟨_, ⟨a, rfl⟩, u₁, hu₁, rfl⟩ := Submodule.mem_sup.1
    ((hPe.isCompl_range_ker hμ hE hF hP hPP').sup_eq_top ▸ Submodule.mem_top (x := f))
  obtain ⟨_, ⟨c, rfl⟩, v₁, hv₁, rfl⟩ := Submodule.mem_sup.1
    ((hQe.isCompl_range_ker hν hE₂ hF₂ hQ hQQ').sup_eq_top ▸ Submodule.mem_top (x := g))
  have hf : (Submodule.Quotient.mk (P a + u₁) :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) = Submodule.Quotient.mk u₁ :=
    (Submodule.Quotient.eq _).2 (by simp)
  have hg : (Submodule.Quotient.mk (Q c + v₁) :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ ⧸ LinearMap.range Q) = Submodule.Quotient.mk v₁ :=
    (Submodule.Quotient.eq _).2 (by simp)
  rw [hf, hg]
  refine (hPe.cokerLpSectionExternalProductBlockEquiv_symm_apply_mk_ker_tmul hv hw hE hF hP hP' hP'e
    hPP' hm₀ hE₂ hF₂ hQ hQe hQ' hQ'e hQQ' hm₂₀ ⟨u₁, hu₁⟩ v₀ u₀ ⟨v₁, hv₁⟩).trans ?_
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  convert toLp_prodTmul_mem_range_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ' a v₀
    u₀ c using 1
  simp [← WithLp.toLp_sub, LpSection.prodTmul_add_left, LpSection.prodTmul_add_right]

include hv hw hE hF hP hPe hP' hP'e hPP' hm₀ hE₂ hF₂ hQ hQe hQ' hQ'e hQQ' hm₂₀ in
/-- **The dimension of the kernel of the external product block** `K` of two elliptic operators is
`dim ker P · dim ker Q + dim coker P · dim coker Q`, the cokernels being those on smooth sections.
-/
theorem finrank_ker_lpSectionExternalProductBlock :
    Module.finrank ℂ (v.lpSectionExternalProductBlock w lam mu).ker =
      Module.finrank ℂ (LinearMap.ker P) * Module.finrank ℂ (LinearMap.ker Q) +
        Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) *
          Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ ⧸ LinearMap.range Q) := by
  have := hPe.finiteDimensional_ker hP
  have := hQe.finiteDimensional_ker hQ
  have := hPe.finiteDimensional_coker hP
  have := hQe.finiteDimensional_coker hQ
  rw [(hPe.kerLpSectionExternalProductBlockEquivTensorCoker hv hw hE hF hP hP' hP'e hPP' hm₀ hE₂
    hF₂ hQ hQe hQ' hQ'e hQQ' hm₂₀).finrank_eq, Module.finrank_prod, Module.finrank_tensorProduct,
    Module.finrank_tensorProduct]

include hv hw hE hF hP hPe hP' hP'e hPP' hm₀ hE₂ hF₂ hQ hQe hQ' hQ'e hQQ' hm₂₀ in
/-- **The dimension of the cokernel of the external product block** `K` of two elliptic operators is
`dim coker P · dim ker Q + dim ker P · dim coker Q`, the cokernels of `P` and `Q` being those on
smooth sections. -/
theorem finrank_coker_lpSectionExternalProductBlock :
    Module.finrank ℂ (WithLp 2
        (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
          LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)) ⧸
        LinearMap.range (v.lpSectionExternalProductBlock w lam mu).toFun) =
      Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) *
          Module.finrank ℂ (LinearMap.ker Q) +
        Module.finrank ℂ (LinearMap.ker P) *
          Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ ⧸ LinearMap.range Q) := by
  have := hPe.finiteDimensional_ker hP
  have := hQe.finiteDimensional_ker hQ
  have := hPe.finiteDimensional_coker hP
  have := hQe.finiteDimensional_coker hQ
  rw [(hPe.cokerLpSectionExternalProductBlockEquiv hv hw hE hF hP hP' hP'e hPP' hm₀ hE₂ hF₂ hQ
    hQe hQ' hQ'e hQQ' hm₂₀).finrank_eq, Module.finrank_prod, Module.finrank_tensorProduct,
    Module.finrank_tensorProduct]

end IsSectionClassicalElliptic

end TauCeti
