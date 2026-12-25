/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum
public import TauCeti.MeasureTheory.Function.LpSection.Action.GradedTensorSum.KernelCokernel

/-!
# The kernel and cokernel of the external product of two equivariant elliptic operators

Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m > 0` over a
compact manifold `M`, with an elliptic classical formal adjoint `P'`, equivariant for a group `G`
acting on `M`, `E` and `F` by isometries of the bundles preserving the measure. Let
`Q : Γ(E₂) → Γ(F₂)` over `N`, with formal adjoint `Q'` and group `H`, be data of the same kind. The
external product block of their `L²` realizations is the operator

`K = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]] : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`

(`HilbertBasis.lpSectionExternalProductBlock`), the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q`. The
group `G × H` acts on the kernel and cokernel of `K`, and there are equivalences of representations

`ker K ≅ (ker P ⊠ ker Q) ⊕ (coker P ⊠ coker Q)` and
`coker K ≅ (coker P ⊠ ker Q) ⊕ (ker P ⊠ coker Q)`,

given by pointwise tensor products of sections. Kernels are those of the closed operators in `L²`,
and cokernels are quotients of `L²` by the ranges. The difference of the two right-hand sides in the
representation ring of `G × H` is `ind_G P ⊠ ind_H Q`, the equivariant index of `K`
(`TauCeti.IsSectionClassicalElliptic.equivariantIndex_graphSndIntertwiningMap_lpSectionExternalProductBlock`).

The equivalences are `HilbertBasis.lpSectionExternalProductBlockKerEquiv` and
`HilbertBasis.lpSectionExternalProductBlockCokerEquiv`. Their hypotheses hold for elliptic
operators: the realizations of `P` and `Q` and the graded tensor sum `D_P ⊗ 1 + Γ ⊗ D_Q` are
Fredholm on their graph spaces, so `P`, `Q` and `K` have closed range, and the Hermitian dilations
`D_P` and `D_Q` have compact resolvent, so finite-dimensional kernels.

## Main result

* `TauCeti.IsSectionClassicalElliptic.exists_equiv_ker_coker_lpSectionExternalProductBlock`: the
  kernel and cokernel of `K` as representations of `G × H`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the kernel and cokernel of the product of a `G`-equivariant and an `H`-equivariant
  elliptic operator).
-/

public section

open Bundle LinearPMap MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace TensorProduct TauCeti.IndependentProd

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

-- Groups `G` and `H` acting on the bundles and preserving the measures, with `P`, `Q` and the
-- external product block equivariant.
variable [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
  [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
  {G H : Type*} [Group G] [MulAction G M] [Group H] [MulAction H N]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ} {Φ₂ : IsometricBundleAction ℂ V₂ E₂ H}
  {Ψ₂ : IsometricBundleAction ℂ W₂ F₂ H} {hνH : ∀ h : H, MeasurePreserving (h • ·) ν ν}
  (hPG : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
    hm).IsEquivariant (Φ.lpSectionRepresentation hμG 2) (Ψ.lpSectionRepresentation hμG 2))
  (hQH : (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
    hφ₂ hχφ₂ Q hm₂).IsEquivariant (Φ₂.lpSectionRepresentation hνH 2)
      (Ψ₂.lpSectionRepresentation hνH 2))
  (hK : (v.lpSectionExternalProductBlock w lam mu).IsEquivariant
    (((Φ.externalTensor Φ₂).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμG hνH) 2).withLpProd 2
      ((Ψ.externalTensor Ψ₂).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμG hνH) 2))
    (((Ψ.externalTensor Φ₂).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμG hνH) 2).withLpProd 2
      ((Φ.externalTensor Ψ₂).lpSectionRepresentation
        (IndependentProd.measurePreserving_smul hμG hνH) 2)))

include hv hw

/-- **The kernel and cokernel of the external product of two equivariant elliptic operators.** Let
`P` and `Q` be elliptic classical pseudodifferential operators of positive orders between Hermitian
bundles over compact manifolds, with elliptic classical formal adjoints `P'` and `Q'`, whose `L²`
realizations commute with the actions of `G` and `H` (the hypotheses `hPG` and `hQH`, proved by
`TauCeti.IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization`). For the external
product block `K = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]` on `L²` sections over `M × N`, which is
equivariant (the hypothesis `hK`, proved by
`HilbertBasis.isEquivariant_lpSectionExternalProductBlock`), there are equivalences of
representations of `G × H`

* `(ker P ⊠ ker Q) ⊕ (coker P ⊠ coker Q) ≅ ker K`, sending `(x ⊗ y, [x'] ⊗ [y'])` to the pair of
  pointwise tensor products `(x ⊠ y, x' ⊠ y')`, where `x'` and `y'` are the representatives of the
  classes in the kernels of the adjoints;
* `(coker P ⊠ ker Q) ⊕ (ker P ⊠ coker Q) ≅ coker K`, sending `([f] ⊗ y, x ⊗ [g])`, for arbitrary
  `L²` sections `f` and `g`, to the class of `(f ⊠ y, x ⊠ g)`. -/
theorem IsSectionClassicalElliptic.exists_equiv_ker_coker_lpSectionExternalProductBlock
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂) :
    (∃ e : Representation.Equiv
        ((hPG.kerRepresentation.toRepresentation.externalTensor
            hQH.kerRepresentation.toRepresentation).prod
          ((graphSndIntertwiningMap hPG).cokerRepresentation.toRepresentation.externalTensor
            (graphSndIntertwiningMap hQH).cokerRepresentation.toRepresentation))
        hK.kerRepresentation.toRepresentation,
      ∀ (x : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).ker)
        (y : (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂
          b₂' hφ₂ hχφ₂ Q hm₂).ker)
        (x' : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm)†.ker)
        (y' : (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂
          b₂' hφ₂ hχφ₂ Q hm₂)†.ker),
        (e (x ⊗ₜ y, Submodule.Quotient.mk (x' : LpSection ℂ W F 2 μ) ⊗ₜ
            Submodule.Quotient.mk (y' : LpSection ℂ W₂ F₂ 2 ν))).val =
          WithLp.toLp 2 (LpSection.prodTmul (x : LpSection ℂ V E 2 μ) (y : LpSection ℂ V₂ E₂ 2 ν),
            LpSection.prodTmul (x' : LpSection ℂ W F 2 μ) (y' : LpSection ℂ W₂ F₂ 2 ν))) ∧
    (∃ e : Representation.Equiv
        (((graphSndIntertwiningMap hPG).cokerRepresentation.toRepresentation.externalTensor
            hQH.kerRepresentation.toRepresentation).prod
          (hPG.kerRepresentation.toRepresentation.externalTensor
            (graphSndIntertwiningMap hQH).cokerRepresentation.toRepresentation))
        (graphSndIntertwiningMap hK).cokerRepresentation.toRepresentation,
      ∀ (f : LpSection ℂ W F 2 μ)
        (y : (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂
          b₂' hφ₂ hχφ₂ Q hm₂).ker)
        (x : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).ker)
        (g : LpSection ℂ W₂ F₂ 2 ν),
        e (Submodule.Quotient.mk f ⊗ₜ y, x ⊗ₜ Submodule.Quotient.mk g) =
          Submodule.Quotient.mk (WithLp.toLp 2
            (LpSection.prodTmul f (y : LpSection ℂ V₂ E₂ 2 ν),
              LpSection.prodTmul (x : LpSection ℂ V E 2 μ) g))) := by
  have hPc := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP
  have hQc := hQe.isClosed_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
    t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ
  have hPd := dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ P hm
  have hQd := dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
    t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂
  -- The Hermitian dilations have compact resolvent, so finite-dimensional kernels.
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ
    hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hP' hP'e hPP' hm₀).finiteDimensional_ker
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂
    b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQe hQ' hQ'e hQQ' hm₂₀).finiteDimensional_ker
  -- The realizations are Fredholm on their graph spaces, so they have closed range.
  have hRP := (hPe.isFredholm_graphSnd_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ
    t' χ hχ b' hφ hχφ hm hP).isClosed_range
  have hRQ := (hQe.isFredholm_graphSnd_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂
    hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ).isClosed_range
  rw [range_graphSnd] at hRP hRQ
  -- The external product block has closed range, since `D_P ⊗ 1 + Γ ⊗ D_Q` is Fredholm.
  have hRK := (HilbertBasis.isFredholm_graphSnd_lpSectionExternalProductBlock
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hPd hv)
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hQd hw)
    (hPe.isFredholm_graphSnd_gradedTensorSum_hermitianDilation hv hw hE hP hP' hP'e hPP' hm₀ hE₂ hQ
      hQe hQ' hQ'e hQQ' hm₂₀)).isClosed_range
  rw [range_graphSnd] at hRK
  exact ⟨⟨HilbertBasis.lpSectionExternalProductBlockKerEquiv hPc hPd hQc hQd hv hw hPG hQH hRP hRQ
      hK,
      HilbertBasis.coe_lpSectionExternalProductBlockKerEquiv_apply_tmul hPc hPd hQc hQd hv hw hPG
        hQH hRP hRQ hK⟩,
    ⟨HilbertBasis.lpSectionExternalProductBlockCokerEquiv hPc hPd hQc hQd hv hw hPG hQH hRP hRQ hK
      hRK,
      HilbertBasis.lpSectionExternalProductBlockCokerEquiv_apply_tmul hPc hPd hQc hQd hv hw hPG hQH
        hRP hRQ hK hRK⟩⟩

end TauCeti
