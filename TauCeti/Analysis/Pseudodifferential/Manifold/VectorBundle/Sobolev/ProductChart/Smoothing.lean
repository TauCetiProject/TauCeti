/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank.ExternalTensor
import TauCeti.Analysis.InnerProductSpace.TensorProduct
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank.Approximation
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor.Norm

/-!
# Amplified operators of negative order are norm limits of operators of order `-∞`

Let `M` and `N` be compact manifolds with finite measures `μ` and `ν` having smooth positive
densities, charted together on `ℝⁿ⁺ⁿ²` by the product charts
(`TauCeti.prodEuclideanChartedSpace`), and let `E`, `F` be Hermitian bundles over `M` and `E₂`,
`F₂` Hermitian bundles over `N`. A classical pseudodifferential operator `S : Γ(E) → Γ(F)` of
negative order, such as the remainder of order `-∞` that a chart decomposition of a classical
operator leaves, acts on the pure tensors of `E ⊠ E₂` by `u ⊠ v ↦ S u ⊠ v`. This amplification
`S ⊗ 1` is not an operator of order `-∞` on `M × N`, and it is not even compact on `L²(M × N)`,
since the identity of `N` is not. This file shows that it is nevertheless a norm limit of
operators of order `-∞` once a derivative is gained: for `r ≥ 1` and `q ≤ 0`, if
`T : H^r(M × N; E ⊠ E₂) → H^q(M × N; F ⊠ E₂)` is a continuous linear map sending every `u ⊠ v` to
`S u ⊠ v`, then for every `δ > 0` some operator `R` of order `-∞` from `E ⊠ E₂` to `F ⊠ E₂` has
`‖T - R‖ ≤ δ` between these Sobolev spaces
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_of_apply_tmul`). The
same holds for `1 ⊗ S` with `S : Γ(E₂) → Γ(F₂)`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_of_tmul_apply`). The
maps `T` themselves exist, and are unique, by
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero` and
`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`.

For elliptic operators `P` and `Q` of order `1`, the operators `P ⊗ 1` and `1 ⊗ Q` on `M × N` are
sums of chart terms, which are close to classical operators on `M × N`
(`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le`), and of the
amplifications of remainders of order `-∞`, which this file approximates. Together they approximate
the entries of the external product `D_P ⊗ 1 + Γ ⊗ D_Q` of Atiyah and Singer by classical operators
in the operator norm from `H¹(M × N)` to `L²(M × N)`.

## The argument

For `S ⊗ 1`, choose finitely many smooth sections `aᵢ` of `E` and `cⱼ` of `E₂` such that, with
`P u = ∑ᵢ ⟪[aᵢ], [u]⟫ aᵢ` and `K v = ∑ⱼ ⟪[cⱼ], [v]⟫ cⱼ`, the operator `S (1 - P)` is small on `L²`
and `1 - K` is small from `H¹` to `L²`
(`TauCeti.exists_norm_sectionChartReading_zero_apply_sub_sum_inner_smul_le`,
`TauCeti.exists_norm_sectionChartReading_zero_sub_sum_inner_smul_le`). The operator sending
`u ⊠ v` to `S (P u) ⊠ K v` has finite rank with smooth kernel, hence order `-∞` on `M × N`, and

`S u ⊠ v - S (P u) ⊠ K v = S (u - P u) ⊠ v + S (P u) ⊠ (v - K v)`.

Read in product chart data, the `L²` norm of a finite sum of pure tensors is the norm of the
corresponding sum in the tensor product of the `L²` readings of the factors
(`TauCeti.norm_sectionChartReading_zero_of_forall_apply_eq_tmul`), and the `H¹` norm of `M × N`
dominates the norms of the partial Sobolev spaces `H¹ ⊗ L²` and `L² ⊗ H¹`
(`TauCeti.norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul`). Bounds of
the factors pass to such sums (`TensorProduct.norm_sum_tmul_le_of_norm_le_left`,
`TensorProduct.norm_sum_tmul_le_of_norm_le_right`), so the difference is small from `H¹` to `L²`
on finite sums of pure tensors, which are dense
(`TauCeti.norm_sub_sectionChartSobolevExtension_le_of_forall_sum_tmul`). Comparing the given chart
data of `M × N` with product data costs only constants.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product, and their approximation by
  operators built from finitely many smooth sections).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace TensorProduct Distributions

namespace TauCeti

/-- The choice of `η` behind the finite-rank approximations: for
`η = δ / (3 (|C₁| + 1) (|C₀| + 1))`, the bound `|C₁| (η + 2 (|K| + η) (η / (|K| + η))) |C₀|`
is at most `δ`. -/
private theorem mul_add_two_mul_div_mul_le {δ C₀ C₁ K : ℝ} (hδ : 0 < δ) :
    |C₁| * ((δ / (3 * (|C₁| + 1) * (|C₀| + 1)) + 2 * (|K| + δ / (3 * (|C₁| + 1) * (|C₀| + 1))) *
      (δ / (3 * (|C₁| + 1) * (|C₀| + 1)) / (|K| + δ / (3 * (|C₁| + 1) * (|C₀| + 1))))) * |C₀|) ≤
      δ := by
  rw [mul_assoc 2, mul_div_cancel₀ _ (by positivity)]
  have h₁ : |C₁| ≤ |C₁| + 1 := by linarith
  have h₀ : |C₀| ≤ |C₀| + 1 := by linarith
  calc _ = δ * (|C₁| / (|C₁| + 1)) * (|C₀| / (|C₀| + 1)) := by field_simp; ring
    _ ≤ δ * 1 * 1 := by
        gcongr
        · exact div_le_one_of_le₀ h₁ (by positivity)
        · exact div_le_one_of_le₀ h₀ (by positivity)
    _ = δ := by ring

/-! ### Finite-rank operators on `M × N` -/

section Product

attribute [local instance] prodEuclideanChartedSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℂ (E' x)] [∀ x, FiniteDimensional ℂ (E' x)] [FiberBundle V' E']
  [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V' E']
  {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] {ν : Measure N} [IsFiniteMeasure ν]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  {V₂' : Type*} [NormedAddCommGroup V₂'] [NormedSpace ℂ V₂'] [FiniteDimensional ℂ V₂']
  {E₂' : N → Type*} [TopologicalSpace (TotalSpace V₂' E₂')] [∀ y, NormedAddCommGroup (E₂' y)]
  [∀ y, InnerProductSpace ℂ (E₂' y)] [∀ y, FiniteDimensional ℂ (E₂' y)] [FiberBundle V₂' E₂']
  [VectorBundle ℝ V₂' E₂'] [VectorBundle ℂ V₂' E₂']
  [ContMDiffVectorBundle ∞ V₂' E₂' 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂' E₂']

/-- **Tensor products of finite-rank operators of the factors have order `-∞` on `M × N`.** For
finitely many smooth sections `aᵢ` of `E` and `cⱼ` of `E₂` and operators `A : Γ(E) → Γ(E')` and
`B : Γ(E₂) → Γ(E₂')`, the operator sending `u ⊠ v` to `A (P u) ⊠ B (K v)`, where
`P u = ∑ᵢ ⟪[aᵢ], [u]⟫ aᵢ` and `K v = ∑ⱼ ⟪[cⱼ], [v]⟫ cⱼ`, is an operator `Q` of order `-∞` from
`E ⊠ E₂` to `E' ⊠ E₂'`: it is the finite-rank operator `σ ↦ ∑ᵢⱼ ⟪[aᵢ ⊠ cⱼ], [σ]⟫ A aᵢ ⊠ B cⱼ`. -/
private theorem exists_mem_sectionSmoothingPseudodifferentialOperators_apply_tmul_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯)
    (B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂', E₂'⟯)
    {k l : ℕ} (a : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (c : Fin l → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E' E₂' p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂') :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂')
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V' V₂', ExternalTensor ℂ E' E₂'⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ u v,
        Q (u.externalTensorComplex v).prodEuclideanChartedSpace =
          ((A (∑ i, ⟪ContMDiffSection.toLp 2 μ (a i), ContMDiffSection.toLp 2 μ u⟫_ℂ •
            a i)).externalTensorComplex
            (B (∑ j, ⟪ContMDiffSection.toLp 2 ν (c j), ContMDiffSection.toLp 2 ν v⟫_ℂ •
              c j))).prodEuclideanChartedSpace := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E' E₂' p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂') :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂')
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- The sections `A aᵢ ⊠ B cⱼ` over `M × N`.
  set y : Fin k × Fin l → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V' V₂',
      ExternalTensor ℂ E' E₂'⟯ :=
    fun ij ↦ ((A (a ij.1)).externalTensorComplex (B (c ij.2))).prodEuclideanChartedSpace
  obtain ⟨Q, hQ, hQσ⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul Finset.univ
      (fun ij ↦ ((a ij.1).externalTensorComplex (c ij.2)).prodEuclideanChartedSpace) y
      (fun _ he ↦ (hμ.prod hν).exists_contDiffOn_integral_eq he)
      (IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace hE hE₂)
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := hν.isPositiveDensityMeasure.isOpenPosMeasure
  refine ⟨Q, hQ, fun u v ↦ ContMDiffSection.toLp_injective (p := 2) (μ := μ.prod ν) ?_⟩
  -- Both sides are `∑ᵢⱼ ⟪[aᵢ], [u]⟫ ⟪[cⱼ], [v]⟫ [A aᵢ ⊠ B cⱼ]`.
  have hσ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) :
      ContMDiffSection.toLp 2 (μ.prod ν) (u.externalTensorComplex v).prodEuclideanChartedSpace =
        LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν v) :=
    ContMDiffSection.toLp_eq_prodTmul _ _ _ fun p ↦ by simp
  have hrhs : ((A (∑ i, ⟪ContMDiffSection.toLp 2 μ (a i), ContMDiffSection.toLp 2 μ u⟫_ℂ •
      a i)).externalTensorComplex
      (B (∑ j, ⟪ContMDiffSection.toLp 2 ν (c j), ContMDiffSection.toLp 2 ν v⟫_ℂ •
        c j))).prodEuclideanChartedSpace = ∑ ij : Fin k × Fin l,
      (⟪ContMDiffSection.toLp 2 μ (a ij.1), ContMDiffSection.toLp 2 μ u⟫_ℂ *
        ⟪ContMDiffSection.toLp 2 ν (c ij.2), ContMDiffSection.toLp 2 ν v⟫_ℂ) • y ij := by
    ext p
    simp only [ContMDiffSection.prodEuclideanChartedSpace_apply,
      ContMDiffSection.externalTensorComplex_apply, map_sum, map_smul, ContMDiffSection.coe_sum,
      Finset.sum_apply, ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply,
      ExternalTensor.sum_tmul, ExternalTensor.tmul_sum, ExternalTensor.smul_tmul',
      ExternalTensor.tmul_smul, Fintype.sum_prod_type, y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ExternalTensor.smul_tmul', smul_smul, mul_comm]
  rw [hQσ, hrhs, map_sum]
  simp [hσ, LpSection.inner_prodTmul, map_smul]

variable {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
  {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V V₂)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V' V₂') (π _ (ExternalTensor ℂ E' E₂'))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V' V₂')}

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm V' E'] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [ContinuousFiberNorm V₂ E₂] [ContinuousFiberNorm V₂' E₂'] in
/-- The estimate behind
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_of_apply_tmul`: let `T`
be a continuous linear map sending every `u ⊠ v` to `A u ⊠ B v`, and `Q` an operator of order `-∞`
sending `u ⊠ v` to `A (P u) ⊠ B (K v)`. If, read in product chart data, the difference
`∑ₗ A sₗ ⊠ B uₗ - ∑ₗ A (P sₗ) ⊠ B (K uₗ)` has `L²` norm at most `c` times the `H¹` norm of
`∑ₗ sₗ ⊠ uₗ`, then the extension of `Q` is within `|C₁| c |C₀|` of `T`, where `C₀` and `C₁` compare
the given chart data of `M × N` with the product data. -/
private theorem norm_sub_sectionChartSobolevExtension_le_of_forall_norm_sum_sub_sum_le
    {ιE κE ιE₂ κE₂ ιE' κE' ιE₂' κE₂' : Type*} [Fintype ιE] [Fintype κE] [Fintype ιE₂]
    [Fintype κE₂] [Fintype ιE'] [Fintype κE'] [Fintype ιE₂'] [Fintype κE₂']
    {eE : ιE → OpenPartialHomeomorph M (CoordinateSpace n)}
    (heE : ∀ i, eE i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψE : ∀ i, 𝓓(⟨(eE i).target, (eE i).open_target⟩, ℝ))
    (tE : ιE → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (tE i)]
    (ρE : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρE : ∀ i, tsupport (ρE i) ⊆ (tE i).baseSet) (bE : Module.Basis κE ℂ V)
    {eE₂ : ιE₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (heE₂ : ∀ i, eE₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    (ψE₂ : ∀ i, 𝓓(⟨(eE₂ i).target, (eE₂ i).open_target⟩, ℝ))
    (tE₂ : ιE₂ → Trivialization V₂ (π V₂ E₂)) [∀ i, MemTrivializationAtlas (tE₂ i)]
    (ρE₂ : ιE₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯)
    (hρE₂ : ∀ i, tsupport (ρE₂ i) ⊆ (tE₂ i).baseSet) (bE₂ : Module.Basis κE₂ ℂ V₂)
    {eE' : ιE' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (heE' : ∀ i, eE' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψE' : ∀ i, 𝓓(⟨(eE' i).target, (eE' i).open_target⟩, ℝ))
    (tE' : ιE' → Trivialization V' (π V' E')) [∀ i, MemTrivializationAtlas (tE' i)]
    (ρE' : ιE' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρE' : ∀ i, tsupport (ρE' i) ⊆ (tE' i).baseSet) (bE' : Module.Basis κE' ℂ V')
    {eE₂' : ιE₂' → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (heE₂' : ∀ i, eE₂' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    (ψE₂' : ∀ i, 𝓓(⟨(eE₂' i).target, (eE₂' i).open_target⟩, ℝ))
    (tE₂' : ιE₂' → Trivialization V₂' (π V₂' E₂')) [∀ i, MemTrivializationAtlas (tE₂' i)]
    (ρE₂' : ιE₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯)
    (hρE₂' : ∀ i, tsupport (ρE₂' i) ⊆ (tE₂' i).baseSet) (bE₂' : Module.Basis κE₂' ℂ V₂')
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂', E₂'⟯}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    {c : ℝ} (hc : 0 ≤ c) (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q C₀ C₁ : ℝ} :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E' E₂' p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂') :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂')
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    (∀ {k : ℕ} (s : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      ‖sectionChartReading (fun ij : ιE' × ιE₂' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE' ij.1) (heE₂' ij.2))
      (fun ij ↦ (eE' ij.1).prodEuclideanCutoff (eE₂' ij.2) (ψE' ij.1) (ψE₂' ij.2))
      (fun ij ↦ (tE' ij.1).externalTensor ℂ (tE₂' ij.2))
      (fun ij ↦ (ρE' ij.1).prodEuclideanMul (ρE₂' ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρE' ij.1) (hρE₂' ij.2)) (ProjectiveTensor.basis bE' bE₂') 0 
        (∑ l, ((A (s l)).externalTensorComplex (B (u l))).prodEuclideanChartedSpace -
          ∑ l, ((A (P (s l))).externalTensorComplex (B (K (u l)))).prodEuclideanChartedSpace)‖ ≤
      c * ‖sectionChartReading (fun ij : ιE × ιE₂ ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE ij.1) (heE₂ ij.2))
      (fun ij ↦ (eE ij.1).prodEuclideanCutoff (eE₂ ij.2) (ψE ij.1) (ψE₂ ij.2))
      (fun ij ↦ (tE ij.1).externalTensor ℂ (tE₂ ij.2))
      (fun ij ↦ (ρE ij.1).prodEuclideanMul (ρE₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρE ij.1) (hρE₂ ij.2)) (ProjectiveTensor.basis bE bE₂) 1 
        (∑ l, ((s l).externalTensorComplex (u l)).prodEuclideanChartedSpace)‖) →
    (∀ σ, ‖sectionChartReading (fun ij : ιE × ιE₂ ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE ij.1) (heE₂ ij.2))
      (fun ij ↦ (eE ij.1).prodEuclideanCutoff (eE₂ ij.2) (ψE ij.1) (ψE₂ ij.2))
      (fun ij ↦ (tE ij.1).externalTensor ℂ (tE₂ ij.2))
      (fun ij ↦ (ρE ij.1).prodEuclideanMul (ρE₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρE ij.1) (hρE₂ ij.2)) (ProjectiveTensor.basis bE bE₂) 1 σ‖ ≤
      C₀ * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖) →
    (∀ τ, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q τ‖ ≤
      C₁ * ‖sectionChartReading (fun ij : ιE' × ιE₂' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE' ij.1) (heE₂' ij.2))
      (fun ij ↦ (eE' ij.1).prodEuclideanCutoff (eE₂' ij.2) (ψE' ij.1) (ψE₂' ij.2))
      (fun ij ↦ (tE' ij.1).externalTensor ℂ (tE₂' ij.2))
      (fun ij ↦ (ρE' ij.1).prodEuclideanMul (ρE₂' ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρE' ij.1) (hρE₂' ij.2)) (ProjectiveTensor.basis bE' bE₂') 0 τ‖) →
    ∀ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
        ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V' V₂', ExternalTensor ℂ E' E₂'⟯,
    Q ∈ sectionSmoothingPseudodifferentialOperators →
    (∀ u v, Q (u.externalTensorComplex v).prodEuclideanChartedSpace =
      ((A (P u)).externalTensorComplex (B (K v))).prodEuclideanChartedSpace) →
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      (∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
        (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V' V₂',
          ExternalTensor ℂ E' E₂'⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (A u p.1 ⊗ₜ[ℂ] B v p.2 : ExternalTensor ℂ E' E₂' p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ Q r q‖ ≤
        |C₁| * (c * |C₀|) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E' E₂' p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂') :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂')
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro hest hC₀ hC₁ Q hQ hQuv T hT
  have key : ∀ x y z w : ℝ, 0 ≤ y → 0 ≤ w → x ≤ C₁ * y → y ≤ c * z → z ≤ C₀ * w →
      x ≤ |C₁| * (c * |C₀|) * w := fun x y z w hy hw hx hyz hz ↦ by
    calc x ≤ |C₁| * y := hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hy)
      _ ≤ |C₁| * (c * (|C₀| * w)) := by
          gcongr
          exact hyz.trans (by gcongr; exact hz.trans (by gcongr; exact le_abs_self _))
      _ = _ := by ring
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N) ∞
  obtain ⟨m', rfl⟩ : ∃ m', q = r - m' := ⟨r - q, by ring⟩
  refine norm_sub_sectionChartSobolevExtension_le_of_forall_sum_tmul hψ₀ hρψ₀ (by positivity)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m'
      hQ) A B hT fun {k s u σ σ'} hσ hσ' ↦ ?_
  -- `σ' - Q σ = ∑ₗ A sₗ ⊠ B uₗ - ∑ₗ A (P sₗ) ⊠ B (K uₗ)`.
  have hσs : σ = ∑ l, ((s l).externalTensorComplex (u l)).prodEuclideanChartedSpace := by
    ext p
    simp [hσ]
  have hσ's : σ' = ∑ l, ((A (s l)).externalTensorComplex (B (u l))).prodEuclideanChartedSpace := by
    ext p
    simp [hσ']
  rw [hσs, hσ's, map_sum]
  simp only [hQuv]
  exact key _ _ _ _ (norm_nonneg _) (norm_nonneg _) (hC₁ _) (hest s u) (hC₀ _)

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E] [ContinuousFiberNorm V' E'] [CompactSpace N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] [ContinuousFiberNorm V₂ E₂] [ContinuousFiberNorm V₂' E₂'] in
/-- The constants comparing the given chart data of `M × N` with product data: the `H¹` norm in
the product data of `E ⊠ E₂` is bounded by the `H^r` norm, `r ≥ 1`, in the given data, and the
`H^q` norm, `q ≤ 0`, in the given data of `E' ⊠ E₂'` by the `L²` norm in its product data, whose
cutoffs add up to `1`. -/
private theorem exists_norm_sectionChartReading_le_prodEuclidean
    {ιE κE ιE₂ κE₂ ιE' κE' ιE₂' κE₂' : Type*} [Fintype ιE] [Fintype κE] [Fintype ιE₂]
    [Fintype κE₂] [Fintype ιE'] [Fintype κE'] [Fintype ιE₂'] [Fintype κE₂']
    {eE : ιE → OpenPartialHomeomorph M (CoordinateSpace n)}
    (heE : ∀ i, eE i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψE : ∀ i, 𝓓(⟨(eE i).target, (eE i).open_target⟩, ℝ))
    (tE : ιE → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (tE i)]
    (ρE : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρE : ∀ i, tsupport (ρE i) ⊆ (tE i).baseSet) (bE : Module.Basis κE ℂ V)
    {eE₂ : ιE₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (heE₂ : ∀ i, eE₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    (ψE₂ : ∀ i, 𝓓(⟨(eE₂ i).target, (eE₂ i).open_target⟩, ℝ))
    (tE₂ : ιE₂ → Trivialization V₂ (π V₂ E₂)) [∀ i, MemTrivializationAtlas (tE₂ i)]
    (ρE₂ : ιE₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯)
    (hρE₂ : ∀ i, tsupport (ρE₂ i) ⊆ (tE₂ i).baseSet) (bE₂ : Module.Basis κE₂ ℂ V₂)
    {eE' : ιE' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (heE' : ∀ i, eE' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψE' : ∀ i, 𝓓(⟨(eE' i).target, (eE' i).open_target⟩, ℝ))
    (tE' : ιE' → Trivialization V' (π V' E')) [∀ i, MemTrivializationAtlas (tE' i)]
    (ρE' : ιE' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρE' : ∀ i, tsupport (ρE' i) ⊆ (tE' i).baseSet) (bE' : Module.Basis κE' ℂ V')
    {eE₂' : ιE₂' → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (heE₂' : ∀ i, eE₂' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    (ψE₂' : ∀ i, 𝓓(⟨(eE₂' i).target, (eE₂' i).open_target⟩, ℝ))
    (tE₂' : ιE₂' → Trivialization V₂' (π V₂' E₂')) [∀ i, MemTrivializationAtlas (tE₂' i)]
    (ρE₂' : ιE₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯)
    (hρE₂' : ∀ i, tsupport (ρE₂' i) ⊆ (tE₂' i).baseSet) (bE₂' : Module.Basis κE₂' ℂ V₂')
    (hψE' : ∀ x, ∑ i, (eE' i).cutoffPullback (heE' i) (ψE' i) 1 x = 1)
    (hρψE' : ∀ i, ∀ y ∈ tsupport (ψE' i), ρE' i ((eE' i).symm y) = 1)
    (hψE₂' : ∀ y, ∑ j, (eE₂' j).cutoffPullback (heE₂' j) (ψE₂' j) 1 y = 1)
    (hρψE₂' : ∀ j, ∀ z ∈ tsupport (ψE₂' j), ρE₂' j ((eE₂' j).symm z) = 1)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 1 ≤ r)
    (hq : q ≤ 0) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E' E₂' p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂') :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂')
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    (∃ C₀, ∀ σ, ‖sectionChartReading (fun ij : ιE × ιE₂ ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE ij.1) (heE₂ ij.2))
      (fun ij ↦ (eE ij.1).prodEuclideanCutoff (eE₂ ij.2) (ψE ij.1) (ψE₂ ij.2))
      (fun ij ↦ (tE ij.1).externalTensor ℂ (tE₂ ij.2))
      (fun ij ↦ (ρE ij.1).prodEuclideanMul (ρE₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρE ij.1) (hρE₂ ij.2)) (ProjectiveTensor.basis bE bE₂) 1 σ‖ ≤
      C₀ * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖) ∧
    ∃ C₁, ∀ τ, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q τ‖ ≤
      C₁ * ‖sectionChartReading (fun ij : ιE' × ιE₂' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE' ij.1) (heE₂' ij.2))
      (fun ij ↦ (eE' ij.1).prodEuclideanCutoff (eE₂' ij.2) (ψE' ij.1) (ψE₂' ij.2))
      (fun ij ↦ (tE' ij.1).externalTensor ℂ (tE₂' ij.2))
      (fun ij ↦ (ρE' ij.1).prodEuclideanMul (ρE₂' ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρE' ij.1) (hρE₂' ij.2)) (ProjectiveTensor.basis bE' bE₂') 0 τ‖ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E' E₂' p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂') :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V' V₂') (ExternalTensor ℂ E' E₂')
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N) ∞
  obtain ⟨C₀, hC₀⟩ := exists_norm_sectionChartReading_apply_le (t := T₀) (hρ := hρ₀) (b := b₀)
    (he' := fun ij : ιE × ιE₂ ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE ij.1) (heE₂ ij.2))
    (φ := fun ij ↦ (eE ij.1).prodEuclideanCutoff (eE₂ ij.2) (ψE ij.1) (ψE₂ ij.2))
    (t' := fun ij ↦ (tE ij.1).externalTensor ℂ (tE₂ ij.2))
    (χ := fun ij ↦ (ρE ij.1).prodEuclideanMul (ρE₂ ij.2))
    (hχ := fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρE ij.1) (hρE₂ ij.2)) (b' := ProjectiveTensor.basis bE bE₂)
    id_mem_sectionClassicalPseudodifferentialOperators hψ₀ hρψ₀ (q := 1) (s := r) (by linarith)
  obtain ⟨C₁, hC₁⟩ := exists_norm_sectionChartReading_apply_le (he' := hc₁) (φ := ψ₁) (t' := T₁)
    (χ := ρ₁) (hχ := hρ₁) (b' := b₁) (he := fun ij : ιE' × ιE₂' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE' ij.1) (heE₂' ij.2))
    (ψ := fun ij ↦ (eE' ij.1).prodEuclideanCutoff (eE₂' ij.2) (ψE' ij.1) (ψE₂' ij.2))
    (t := fun ij ↦ (tE' ij.1).externalTensor ℂ (tE₂' ij.2))
    (ρ := fun ij ↦ (ρE' ij.1).prodEuclideanMul (ρE₂' ij.2))
    (hρ := fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρE' ij.1) (hρE₂' ij.2)) (b := ProjectiveTensor.basis bE' bE₂')
    id_mem_sectionClassicalPseudodifferentialOperators
    (OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply heE' heE₂' hψE' hψE₂')
    (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψE' ij.1) (hρψE₂' ij.2))
    (q := q) (s := 0) (by linarith)
  exact ⟨⟨C₀, hC₀⟩, C₁, hC₁⟩

end Product


section RTensor

attribute [local instance] prodEuclideanChartedSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [∀ x, FiniteDimensional ℂ (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] {ν : Measure N} [IsFiniteMeasure ν]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]

variable {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
  {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V V₂)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ W V₂) (π _ (ExternalTensor ℂ F E₂))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ W V₂)}

/-- The choice of the finite-rank approximations behind
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_of_apply_tmul`, for
given factor data and constants comparing the chart data of `M × N` with product data. -/
private theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_aux_rTensor
    {ιE κE ιF κF ιE₂ κE₂ : Type*} [Fintype ιE] [Fintype κE] [Fintype ιF] [Fintype κF]
    [Fintype ιE₂] [Fintype κE₂]
    {eE : ιE → OpenPartialHomeomorph M (CoordinateSpace n)}
    (heE : ∀ i, eE i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψE : ∀ i, 𝓓(⟨(eE i).target, (eE i).open_target⟩, ℝ))
    (tE : ιE → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (tE i)]
    (ρE : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρE : ∀ i, tsupport (ρE i) ⊆ (tE i).baseSet) (bE : Module.Basis κE ℂ V)
    {eF : ιF → OpenPartialHomeomorph M (CoordinateSpace n)}
    (heF : ∀ i, eF i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψF : ∀ i, 𝓓(⟨(eF i).target, (eF i).open_target⟩, ℝ))
    (tF : ιF → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (tF i)]
    (ρF : ιF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρF : ∀ i, tsupport (ρF i) ⊆ (tF i).baseSet) (bF : Module.Basis κF ℂ W)
    {eE₂ : ιE₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (heE₂ : ∀ i, eE₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    (ψE₂ : ∀ i, 𝓓(⟨(eE₂ i).target, (eE₂ i).open_target⟩, ℝ))
    (tE₂ : ιE₂ → Trivialization V₂ (π V₂ E₂)) [∀ i, MemTrivializationAtlas (tE₂ i)]
    (ρE₂ : ιE₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯)
    (hρE₂ : ∀ i, tsupport (ρE₂ i) ⊆ (tE₂ i).baseSet) (bE₂ : Module.Basis κE₂ ℂ V₂)
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hψE : ∀ x, ∑ i, (eE i).cutoffPullback (heE i) (ψE i) 1 x = 1)
    (hρψE : ∀ i, ∀ y ∈ tsupport (ψE i), ρE i ((eE i).symm y) = 1)
    (hψE₂ : ∀ y, ∑ j, (eE₂ j).cutoffPullback (heE₂ j) (ψE₂ j) 1 y = 1)
    (hρψE₂ : ∀ j, ∀ z ∈ tsupport (ψE₂ j), ρE₂ j ((eE₂ j).symm z) = 1) {m : ℝ} (hm : m < 0)
    {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hS : S ∈ sectionClassicalPseudodifferentialOperators m) {KS : ℝ}
    (hKS : ∀ u, ‖sectionChartReading heF ψF tF ρF hρF bF 0 (S u)‖ ≤
      KS * ‖sectionChartReading heE ψE tE ρE hρE bE 0 u‖)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q C₀ C₁ δ : ℝ}
    (hδ : 0 < δ) :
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
    (∀ σ, ‖sectionChartReading (fun ij : ιE × ιE₂ ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE ij.1) (heE₂ ij.2))
      (fun ij ↦ (eE ij.1).prodEuclideanCutoff (eE₂ ij.2) (ψE ij.1) (ψE₂ ij.2))
      (fun ij ↦ (tE ij.1).externalTensor ℂ (tE₂ ij.2))
      (fun ij ↦ (ρE ij.1).prodEuclideanMul (ρE₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρE ij.1) (hρE₂ ij.2)) (ProjectiveTensor.basis bE bE₂) 1 σ‖ ≤
      C₀ * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖) →
    (∀ τ, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q τ‖ ≤
      C₁ * ‖sectionChartReading (fun ij : ιF × ιE₂ ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heF ij.1) (heE₂ ij.2))
      (fun ij ↦ (eF ij.1).prodEuclideanCutoff (eE₂ ij.2) (ψF ij.1) (ψE₂ ij.2))
      (fun ij ↦ (tF ij.1).externalTensor ℂ (tE₂ ij.2))
      (fun ij ↦ (ρF ij.1).prodEuclideanMul (ρE₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρF ij.1) (hρE₂ ij.2)) (ProjectiveTensor.basis bF bE₂) 0 τ‖) →
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      (∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
        (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂,
          ExternalTensor ℂ F E₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (S u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ F E₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∃ R, R ∈ sectionSmoothingPseudodifferentialOperators ∧
        ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ R r q‖ ≤ δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro hC₀ hC₁ T hT
  -- Finite-rank approximations `P` on `M` and `K` on `N`.
  obtain ⟨η, hη_def⟩ : ∃ η, η = δ / (3 * (|C₁| + 1) * (|C₀| + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; positivity
  have hKη : 0 < |KS| + η := by positivity
  obtain ⟨k, a, ha⟩ := exists_norm_sectionChartReading_zero_apply_sub_sum_inner_smul_le hμ hψE hρψE
    hm hS heF ψF tF ρF hρF bF hη (t := tE) (hρ := hρE) (b := bE)
  obtain ⟨l, c, hc⟩ := exists_norm_sectionChartReading_zero_sub_sum_inner_smul_le hν hψE₂ hρψE₂
    one_pos (ε := η / (|KS| + η)) (div_pos hη hKη) (t := tE₂) (hρ := hρE₂) (b := bE₂)
  obtain ⟨Q, hQ, hQuv⟩ := exists_mem_sectionSmoothingPseudodifferentialOperators_apply_tmul_eq hμ
    hν hE hE₂ S LinearMap.id a c
  set P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
    ∑ i, ((innerₛₗ ℂ (ContMDiffSection.toLp 2 μ (a i))).comp
      (ContMDiffSection.toLp 2 μ)).smulRight (a i)
  set K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ :=
    ∑ j, ((innerₛₗ ℂ (ContMDiffSection.toLp 2 ν (c j))).comp
      (ContMDiffSection.toLp 2 ν)).smulRight (c j)
  have hPu (u) :
      P u = ∑ i, ⟪ContMDiffSection.toLp 2 μ (a i), ContMDiffSection.toLp 2 μ u⟫_ℂ • a i := by
    simp [P]
  have hKv (v) :
      K v = ∑ j, ⟪ContMDiffSection.toLp 2 ν (c j), ContMDiffSection.toLp 2 ν v⟫_ℂ • c j := by
    simp [K]
  refine ⟨Q, hQ, (norm_sub_sectionChartSobolevExtension_le_of_forall_norm_sum_sub_sum_le
    heE ψE tE ρE hρE bE heE₂ ψE₂ tE₂ ρE₂ hρE₂ bE₂ heF ψF tF ρF hρF bF heE₂ ψE₂ tE₂ ρE₂ hρE₂ bE₂
    (A := S) (B := fun v ↦ v) (P := P) (K := K) (by positivity) hψ₀ hρψ₀
    (fun s u ↦ norm_sectionChartReading_zero_sum_sub_sum_le_rTensor heE ψE tE ρE hρE bE heE₂ ψE₂
      tE₂ ρE₂ hρE₂ bE₂ heF ψF tF ρF hρF bF hη.le (div_pos hη hKη).le hKS
      (fun u ↦ by rw [hPu]; exact ha u) (fun v ↦ by rw [hKv]; exact hc v) s u)
    hC₀ hC₁ Q hQ (fun u v ↦ by rw [hQuv, hPu, hKv]; rfl) T hT).trans ?_⟩
  subst hη_def
  exact mul_add_two_mul_div_mul_le hδ

/-- **`S ⊗ 1` is a norm limit of operators of order `-∞` on `M × N`.** Let `μ` and `ν` be finite
measures with smooth positive densities on compact `M` and `N`, let the Hermitian metrics of `E`
and `E₂` be smooth, and let `S : Γ(E) → Γ(F)` be a classical pseudodifferential operator of
negative order, for instance an operator of order `-∞`. Read the sections of `E ⊠ E₂` and of
`F ⊠ E₂` over `M × N` with any chart and frame data, those of `E ⊠ E₂` with cutoffs adding up to `1`
and frame cutoffs equal to `1` over them. For `r ≥ 1` and `q ≤ 0`, let
`T : H^r(M × N; E ⊠ E₂) → H^q(M × N; F ⊠ E₂)` be the amplification `S ⊗ 1`, the continuous linear
map sending every pure tensor `u ⊠ v` to `S u ⊠ v`. Then for every `δ > 0` there is an operator `R`
of order `-∞` from `E ⊠ E₂` to `F ⊠ E₂` whose extension to these Sobolev spaces is within `δ` of
`T` in operator norm.

`S ⊗ 1` is not itself of order `-∞`, nor even compact on `L²`, since the identity of the second
factor is not; the gain of a derivative from `H^r` to `H^q` is what makes it a norm limit. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_of_apply_tmul
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂) {m : ℝ} (hm : m < 0)
    {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hS : S ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 1 ≤ r)
    (hq : q ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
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
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      (∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
        (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂,
          ExternalTensor ℂ F E₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (S u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ F E₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∃ R, R ∈ sectionSmoothingPseudodifferentialOperators ∧
        ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ R r q‖ ≤ δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T hT
  -- Chart data of the factors, with cutoffs adding up to `1`.
  obtain ⟨_, cE, ψE, ρE, hψE, hρE, hρψE⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V)
      (V := E)
  obtain ⟨_, cF, ψF, ρF, hψF, hρF, hρψF⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W)
      (V := F)
  obtain ⟨_, cE₂, ψE₂, ρE₂, hψE₂, hρE₂, hρψE₂⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n₂) (F := V₂)
      (V := E₂)
  set bE := Module.finBasis ℂ V
  set bF := Module.finBasis ℂ W
  set bE₂ := Module.finBasis ℂ V₂
  obtain ⟨KS, hKS⟩ := exists_norm_sectionChartReading_apply_le
    (he := fun i ↦ IsManifold.chart_mem_maximalAtlas (cE i)) (ψ := ψE)
    (t := fun i ↦ trivializationAt V E (cE i)) (hρ := hρE) (b := bE)
    (he' := fun i ↦ IsManifold.chart_mem_maximalAtlas (cF i)) (φ := ψF)
    (t' := fun i ↦ trivializationAt W F (cF i)) (hχ := hρF) (b' := bF) hS hψE hρψE
    (q := 0) (s := 0) (by linarith)
  obtain ⟨⟨C₀, hC₀⟩, C₁, hC₁⟩ := exists_norm_sectionChartReading_le_prodEuclidean
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE i)) ψE
    (fun i ↦ trivializationAt V E (cE i)) ρE hρE bE
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE₂ i)) ψE₂
    (fun i ↦ trivializationAt V₂ E₂ (cE₂ i)) ρE₂ hρE₂ bE₂
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cF i)) ψF
    (fun i ↦ trivializationAt W F (cF i)) ρF hρF bF
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE₂ i)) ψE₂
    (fun i ↦ trivializationAt V₂ E₂ (cE₂ i)) ρE₂ hρE₂ bE₂
    hψF hρψF hψE₂ hρψE₂ hψ₀ hρψ₀ hr hq (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀)
    (T₁ := T₁) (hρ₁ := hρ₁) (b₁ := b₁)
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_aux_rTensor
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE i)) ψE (fun i ↦ trivializationAt V E (cE i)) ρE
    hρE bE (fun i ↦ IsManifold.chart_mem_maximalAtlas (cF i)) ψF
    (fun i ↦ trivializationAt W F (cF i)) ρF hρF bF
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE₂ i)) ψE₂
    (fun i ↦ trivializationAt V₂ E₂ (cE₂ i)) ρE₂ hρE₂ bE₂
    hμ hν hE hE₂ hψE hρψE hψE₂ hρψE₂ hm hS hKS hψ₀ hρψ₀ hδ hC₀ hC₁ T hT

end RTensor


section LTensor

attribute [local instance] prodEuclideanChartedSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] {ν : Measure N} [IsFiniteMeasure ν]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ y, NormedAddCommGroup (F₂ y)]
  [∀ y, InnerProductSpace ℂ (F₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)] [FiberBundle W₂ F₂]
  [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂]

variable {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
  {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V V₂)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V W₂) (π _ (ExternalTensor ℂ E F₂))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V W₂)}

/-- The choice of the finite-rank approximations behind
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_of_tmul_apply`, for
given factor data and constants comparing the chart data of `M × N` with product data. -/
private theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_aux_lTensor
    {ιE κE ιE₂ κE₂ ιF₂ κF₂ : Type*} [Fintype ιE] [Fintype κE] [Fintype ιE₂] [Fintype κE₂]
    [Fintype ιF₂] [Fintype κF₂]
    {eE : ιE → OpenPartialHomeomorph M (CoordinateSpace n)}
    (heE : ∀ i, eE i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψE : ∀ i, 𝓓(⟨(eE i).target, (eE i).open_target⟩, ℝ))
    (tE : ιE → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (tE i)]
    (ρE : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρE : ∀ i, tsupport (ρE i) ⊆ (tE i).baseSet) (bE : Module.Basis κE ℂ V)
    {eE₂ : ιE₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (heE₂ : ∀ i, eE₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    (ψE₂ : ∀ i, 𝓓(⟨(eE₂ i).target, (eE₂ i).open_target⟩, ℝ))
    (tE₂ : ιE₂ → Trivialization V₂ (π V₂ E₂)) [∀ i, MemTrivializationAtlas (tE₂ i)]
    (ρE₂ : ιE₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯)
    (hρE₂ : ∀ i, tsupport (ρE₂ i) ⊆ (tE₂ i).baseSet) (bE₂ : Module.Basis κE₂ ℂ V₂)
    {eF₂ : ιF₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (heF₂ : ∀ i, eF₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    (ψF₂ : ∀ i, 𝓓(⟨(eF₂ i).target, (eF₂ i).open_target⟩, ℝ))
    (tF₂ : ιF₂ → Trivialization W₂ (π W₂ F₂)) [∀ i, MemTrivializationAtlas (tF₂ i)]
    (ρF₂ : ιF₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯)
    (hρF₂ : ∀ i, tsupport (ρF₂ i) ⊆ (tF₂ i).baseSet) (bF₂ : Module.Basis κF₂ ℂ W₂)
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hψE : ∀ x, ∑ i, (eE i).cutoffPullback (heE i) (ψE i) 1 x = 1)
    (hρψE : ∀ i, ∀ y ∈ tsupport (ψE i), ρE i ((eE i).symm y) = 1)
    (hψE₂ : ∀ y, ∑ j, (eE₂ j).cutoffPullback (heE₂ j) (ψE₂ j) 1 y = 1)
    (hρψE₂ : ∀ j, ∀ z ∈ tsupport (ψE₂ j), ρE₂ j ((eE₂ j).symm z) = 1) {m : ℝ} (hm : m < 0)
    {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hS : S ∈ sectionClassicalPseudodifferentialOperators m) {KS : ℝ}
    (hKS : ∀ v, ‖sectionChartReading heF₂ ψF₂ tF₂ ρF₂ hρF₂ bF₂ 0 (S v)‖ ≤
      KS * ‖sectionChartReading heE₂ ψE₂ tE₂ ρE₂ hρE₂ bE₂ 0 v‖)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q C₀ C₁ δ : ℝ}
    (hδ : 0 < δ) :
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
    (∀ σ, ‖sectionChartReading (fun ij : ιE × ιE₂ ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE ij.1) (heE₂ ij.2))
      (fun ij ↦ (eE ij.1).prodEuclideanCutoff (eE₂ ij.2) (ψE ij.1) (ψE₂ ij.2))
      (fun ij ↦ (tE ij.1).externalTensor ℂ (tE₂ ij.2))
      (fun ij ↦ (ρE ij.1).prodEuclideanMul (ρE₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρE ij.1) (hρE₂ ij.2)) (ProjectiveTensor.basis bE bE₂) 1 σ‖ ≤
      C₀ * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖) →
    (∀ τ, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q τ‖ ≤
      C₁ * ‖sectionChartReading (fun ij : ιE × ιF₂ ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (heE ij.1) (heF₂ ij.2))
      (fun ij ↦ (eE ij.1).prodEuclideanCutoff (eF₂ ij.2) (ψE ij.1) (ψF₂ ij.2))
      (fun ij ↦ (tE ij.1).externalTensor ℂ (tF₂ ij.2))
      (fun ij ↦ (ρE ij.1).prodEuclideanMul (ρF₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρE ij.1) (hρF₂ ij.2)) (ProjectiveTensor.basis bE bF₂) 0 τ‖) →
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      (∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
        (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂,
          ExternalTensor ℂ E F₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (u p.1 ⊗ₜ[ℂ] S v p.2 : ExternalTensor ℂ E F₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∃ R, R ∈ sectionSmoothingPseudodifferentialOperators ∧
        ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ R r q‖ ≤ δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro hC₀ hC₁ T hT
  -- Finite-rank approximations `P` on `M` and `K` on `N`.
  obtain ⟨η, hη_def⟩ : ∃ η, η = δ / (3 * (|C₁| + 1) * (|C₀| + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; positivity
  have hKη : 0 < |KS| + η := by positivity
  obtain ⟨k, a, ha⟩ := exists_norm_sectionChartReading_zero_sub_sum_inner_smul_le hμ hψE hρψE
    one_pos (ε := η / (|KS| + η)) (div_pos hη hKη) (t := tE) (hρ := hρE) (b := bE)
  obtain ⟨l, c, hc⟩ := exists_norm_sectionChartReading_zero_apply_sub_sum_inner_smul_le hν hψE₂
    hρψE₂ hm hS heF₂ ψF₂ tF₂ ρF₂ hρF₂ bF₂ hη (t := tE₂) (hρ := hρE₂) (b := bE₂)
  obtain ⟨Q, hQ, hQuv⟩ := exists_mem_sectionSmoothingPseudodifferentialOperators_apply_tmul_eq hμ
    hν hE hE₂ LinearMap.id S a c
  set P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
    ∑ i, ((innerₛₗ ℂ (ContMDiffSection.toLp 2 μ (a i))).comp
      (ContMDiffSection.toLp 2 μ)).smulRight (a i)
  set K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ :=
    ∑ j, ((innerₛₗ ℂ (ContMDiffSection.toLp 2 ν (c j))).comp
      (ContMDiffSection.toLp 2 ν)).smulRight (c j)
  have hPu (u) :
      P u = ∑ i, ⟪ContMDiffSection.toLp 2 μ (a i), ContMDiffSection.toLp 2 μ u⟫_ℂ • a i := by
    simp [P]
  have hKv (v) :
      K v = ∑ j, ⟪ContMDiffSection.toLp 2 ν (c j), ContMDiffSection.toLp 2 ν v⟫_ℂ • c j := by
    simp [K]
  refine ⟨Q, hQ, (norm_sub_sectionChartSobolevExtension_le_of_forall_norm_sum_sub_sum_le
    heE ψE tE ρE hρE bE heE₂ ψE₂ tE₂ ρE₂ hρE₂ bE₂ heE ψE tE ρE hρE bE heF₂ ψF₂ tF₂ ρF₂ hρF₂ bF₂
    (A := fun u ↦ u) (B := S) (P := P) (K := K) (by positivity) hψ₀ hρψ₀
    (fun s u ↦ norm_sectionChartReading_zero_sum_sub_sum_le_lTensor heE ψE tE ρE hρE bE heE₂ ψE₂
      tE₂ ρE₂ hρE₂ bE₂ heF₂ ψF₂ tF₂ ρF₂ hρF₂ bF₂ hη.le (div_pos hη hKη).le hKS
      (fun v ↦ by rw [hKv]; exact hc v) (fun u ↦ by rw [hPu]; exact ha u) s u)
    hC₀ hC₁ Q hQ (fun u v ↦ by rw [hQuv, hPu, hKv]; rfl) T hT).trans ?_⟩
  subst hη_def
  exact mul_add_two_mul_div_mul_le hδ

/-- **`1 ⊗ S` is a norm limit of operators of order `-∞` on `M × N`.** Let `μ` and `ν` be finite
measures with smooth positive densities on compact `M` and `N`, let the Hermitian metrics of `E`
and `E₂` be smooth, and let `S : Γ(E₂) → Γ(F₂)` be a classical pseudodifferential operator of
negative order, for instance an operator of order `-∞`. Read the sections of `E ⊠ E₂` and of
`E ⊠ F₂` over `M × N` with any chart and frame data, those of `E ⊠ E₂` with cutoffs adding up to `1`
and frame cutoffs equal to `1` over them. For `r ≥ 1` and `q ≤ 0`, let
`T : H^r(M × N; E ⊠ E₂) → H^q(M × N; E ⊠ F₂)` be the amplification `1 ⊗ S`, the continuous linear
map sending every pure tensor `u ⊠ v` to `u ⊠ S v`. Then for every `δ > 0` there is an operator `R`
of order `-∞` from `E ⊠ E₂` to `E ⊠ F₂` whose extension to these Sobolev spaces is within `δ` of
`T` in operator norm. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_of_tmul_apply
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂) {m : ℝ} (hm : m < 0)
    {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hS : S ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 1 ≤ r)
    (hq : q ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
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
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      (∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
        (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂,
          ExternalTensor ℂ E F₂⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (u p.1 ⊗ₜ[ℂ] S v p.2 : ExternalTensor ℂ E F₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∃ R, R ∈ sectionSmoothingPseudodifferentialOperators ∧
        ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ R r q‖ ≤ δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T hT
  -- Chart data of the factors, with cutoffs adding up to `1`.
  obtain ⟨_, cE, ψE, ρE, hψE, hρE, hρψE⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V)
      (V := E)
  obtain ⟨_, cE₂, ψE₂, ρE₂, hψE₂, hρE₂, hρψE₂⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n₂) (F := V₂)
      (V := E₂)
  obtain ⟨_, cF₂, ψF₂, ρF₂, hψF₂, hρF₂, hρψF₂⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n₂) (F := W₂)
      (V := F₂)
  set bE := Module.finBasis ℂ V
  set bE₂ := Module.finBasis ℂ V₂
  set bF₂ := Module.finBasis ℂ W₂
  obtain ⟨KS, hKS⟩ := exists_norm_sectionChartReading_apply_le
    (he := fun i ↦ IsManifold.chart_mem_maximalAtlas (cE₂ i)) (ψ := ψE₂)
    (t := fun i ↦ trivializationAt V₂ E₂ (cE₂ i)) (hρ := hρE₂) (b := bE₂)
    (he' := fun i ↦ IsManifold.chart_mem_maximalAtlas (cF₂ i)) (φ := ψF₂)
    (t' := fun i ↦ trivializationAt W₂ F₂ (cF₂ i)) (hχ := hρF₂) (b' := bF₂) hS hψE₂ hρψE₂
    (q := 0) (s := 0) (by linarith)
  obtain ⟨⟨C₀, hC₀⟩, C₁, hC₁⟩ := exists_norm_sectionChartReading_le_prodEuclidean
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE i)) ψE
    (fun i ↦ trivializationAt V E (cE i)) ρE hρE bE
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE₂ i)) ψE₂
    (fun i ↦ trivializationAt V₂ E₂ (cE₂ i)) ρE₂ hρE₂ bE₂
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE i)) ψE
    (fun i ↦ trivializationAt V E (cE i)) ρE hρE bE
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cF₂ i)) ψF₂
    (fun i ↦ trivializationAt W₂ F₂ (cF₂ i)) ρF₂ hρF₂ bF₂
    hψE hρψE hψF₂ hρψF₂ hψ₀ hρψ₀ hr hq (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀)
    (T₁ := T₁) (hρ₁ := hρ₁) (b₁ := b₁)
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_le_aux_lTensor
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE i)) ψE (fun i ↦ trivializationAt V E (cE i)) ρE
    hρE bE (fun i ↦ IsManifold.chart_mem_maximalAtlas (cE₂ i)) ψE₂
    (fun i ↦ trivializationAt V₂ E₂ (cE₂ i)) ρE₂ hρE₂ bE₂
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (cF₂ i)) ψF₂
    (fun i ↦ trivializationAt W₂ F₂ (cF₂ i)) ρF₂ hρF₂ bF₂
    hμ hν hE hE₂ hψE hρψE hψE₂ hρψE₂ hm hS hKS hψ₀ hρψ₀ hδ hC₀ hC₁ T hT

end LTensor

end TauCeti
