/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.Amplification
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.ContMDiff
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor

/-!
# Truncation in a product eigenbasis on the Sobolev spaces of `M × N`

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ²`, charted together on `ℝⁿ⁺ⁿ²` by
the product charts (`TauCeti.prodEuclideanChartedSpace`), with finite measures `μ` and `ν` having
smooth positive densities, and let `E → M` and `E₂ → N` be smooth complex bundles with Hermitian
fibres. Hilbert bases `b` of `L²(E, μ)` and `b₂` of `L²(E₂, ν)` give the product basis
`B = b ⊠ b₂` of `L²(E ⊠ E₂, μ ⊗ ν)` (`HilbertBasis.externalTensor`). Suppose that `b` diagonalizes
a classical pseudodifferential operator `P : Γ(E) → Γ(E)` of order `m ≥ 0` with real eigenvalues
`λᵢ`, in the sense that

`⟪bᵢ, [P s]⟫ = λᵢ ⟪bᵢ, [s]⟫` for every smooth section `s`,

as when `bᵢ` is the class of a smooth eigensection `P uᵢ = λᵢ uᵢ` of a formally self-adjoint `P`
(`TauCeti.IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq`), and that `b₂` likewise
diagonalizes `Q : Γ(E₂) → Γ(E₂)` of order `m₂ ≥ 0` with real eigenvalues `μⱼ`. The truncation at
`R` is the coordinate projection

`Π_R = B.projection {(i, j) | λᵢ² + μⱼ² ≤ R²}`.

Read the sections of `E ⊠ E₂` with any chart and frame data of `M × N` whose cutoffs add up to `1`
and whose frame cutoffs equal `1` over them, and let `J : H^r(M × N; E ⊠ E₂) → L²(E ⊠ E₂, μ ⊗ ν)`
be the inclusion (`TauCeti.sectionChartSobolevToLpSection`). This file shows that for
`r ≥ max m m₂` there is a constant `C` such that

`‖J x - Π_R (J x)‖ ≤ C R⁻¹ ‖x‖_{H^r}` for all `R > 0` and `x ∈ H^r(M × N; E ⊠ E₂)`

(`TauCeti.exists_norm_sub_projection_externalTensor_apply_le`), and hence
`‖S ∘ J - S ∘ Π_R ∘ J‖ ≤ C ‖S‖ / R` for every bounded operator `S` on `L²(E ⊠ E₂, μ ⊗ ν)`
(`TauCeti.exists_norm_comp_sub_comp_projection_externalTensor_comp_le`). Both rest on the bound
`∑ (λᵢ² + μⱼ²) |⟪B (i, j), J x⟫|² ≤ (C ‖x‖_{H^r})²`
(`TauCeti.exists_forall_hasSum_sq_add_sq_mul_norm_inner_externalTensor_sq_le`): `J x` lies in the
form domain of the operator with eigenvalues `λᵢ² + μⱼ²` in `B`.

When `Π_R` keeps finitely many basis vectors, for instance when `λ` and `μ` are the discrete
spectra of elliptic operators, the Hermitian metrics of `E` and `E₂` are smooth, every kept `bᵢ`
and `b₂ⱼ` is the class of a smooth section (as for eigensections of elliptic operators), and `S`
sends each kept `bᵢ ⊠ b₂ⱼ` to the class of a smooth section, then `S ∘ Π_R` is given on smooth
sections by an operator of order `-∞` on `M × N`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod`).
So bounded operators such as the amplifications `S ⊗ 1` of smoothing remainders are approximated
in the operator norm from `H^r(M × N)` by truncations that act on smooth sections as operators of
order `-∞` on the product. These are the residual terms to be added to the classical
approximations of the chart terms of `P ⊗ 1` and `1 ⊗ Q`
(`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le`). For real bundles and
the `H¹` space of a connection the same estimate is
`CovariantDerivative.SobolevH1.norm_comp_toLp_sub_comp_projection_tensorProduct_comp_toLp_le`, and
on the graph space of the graded tensor sum it is
`HilbertBasis.norm_comp_graphFst_sub_comp_projection_comp_graphFst_le`.

## The argument

The amplifications `P ⊗ 1` and `1 ⊗ Q` act from `H^r(M × N; E ⊠ E₂)` to
`H⁰(M × N; E ⊠ E₂) ≃ L²(E ⊠ E₂, μ ⊗ ν)`
(`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_apply_tmul`,
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_apply`), and they are
diagonal in `B`: the coordinates of `(P ⊗ 1) x` are `λᵢ ⟪B (i, j), J x⟫`. On a pure tensor `s ⊠ u`
this is `⟪bᵢ ⊠ b₂ⱼ, [P s ⊠ u]⟫ = ⟪bᵢ, [P s]⟫ ⟪b₂ⱼ, [u]⟫` (`TauCeti.LpSection.inner_prodTmul`), and
both sides are continuous in `x`, so it holds everywhere since pure tensors are dense
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). By Parseval's identity

`∑ (λᵢ² + μⱼ²) |⟪B (i, j), J x⟫|² = ‖(P ⊗ 1) x‖² + ‖(1 ⊗ Q) x‖² ≤ C² ‖x‖²_{H^r}`,

and the coordinates of `J x - Π_R (J x)` live where `λᵢ² + μⱼ² > R²`
(`HilbertBasis.mul_norm_apply_sub_apply_projection_le_of_hasSum`).

The fibres of `E ⊠ E₂` are given the real structure restricted from their complex structure
(`Module.complexToReal`), which is the one under which `H⁰(M × N; E ⊠ E₂)` is identified with
`L²(E ⊠ E₂, μ ⊗ ν)`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the product of two elliptic operators, and the approximation of bounded
  operators on the product by finite-rank operators built from eigensections).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace TensorProduct Distributions

namespace TauCeti

variable {n n₂ : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {μ : Measure M} [IsFiniteMeasure μ] {ν : Measure N} [IsFiniteMeasure ν]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

variable {κ ι₀ : Type*} [Fintype κ] [Fintype ι₀]
  {c : κ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc : ∀ k, c k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ : ∀ k, 𝓓(⟨(c k).target, (c k).open_target⟩, ℝ)}
  {T : κ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
  [∀ k, MemTrivializationAtlas (T k)]
  {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ : ∀ k, tsupport (ρ k) ⊆ (T k).baseSet} {β : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V V₂)}
  {ι ι₂ : Type*} {b : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)}
  {b₂ : HilbertBasis ι₂ ℂ (LpSection ℂ V₂ E₂ 2 ν)}

variable (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
  (hψ : ∀ p, ∑ k, (c k).cutoffPullback (hc k) (ψ k) 1 p = 1)
  (hρψ : ∀ k, ∀ z ∈ tsupport (ψ k), ρ k ((c k).symm z) = 1)

include hμ hν hψ hρψ

/-- **Coordinates of a tensor product of operators in a product basis.** Let
`A : H^r(M × N; E ⊠ E₂) → H⁰(M × N; E ⊠ E₂)` send every pure tensor `s ⊠ u` to `A₁ s ⊠ A₂ u`, and
suppose `⟪bᵢ, [A₁ s]⟫ = aᵢ ⟪bᵢ, [s]⟫` and `⟪b₂ⱼ, [A₂ u]⟫ = a₂ⱼ ⟪b₂ⱼ, [u]⟫` for all smooth
sections. Then the coordinates of `A x` in `b ⊠ b₂` are those of `x` multiplied by `aᵢ a₂ⱼ`. -/
private theorem inner_externalTensor_apply_eq_mul
    {A₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {A₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    {a : ι → ℂ} {a₂ : ι₂ → ℂ}
    (hA₁ : ∀ i s, ⟪b i, ContMDiffSection.toLp 2 μ (A₁ s)⟫_ℂ =
      a i * ⟪b i, ContMDiffSection.toLp 2 μ s⟫_ℂ)
    (hA₂ : ∀ j u, ⟪b₂ j, ContMDiffSection.toLp 2 ν (A₂ u)⟫_ℂ =
      a₂ j * ⟪b₂ j, ContMDiffSection.toLp 2 ν u⟫_ℂ) {r : ℝ} (hr : 0 ≤ r) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ A : sectionChartSobolevSpace hc ψ T ρ hρ β r →L[ℂ] sectionChartSobolevSpace hc ψ T ρ hρ β 0,
      (∀ (σ σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (A₁ s p.1 ⊗ₜ[ℂ] A₂ u p.2 : ExternalTensor ℂ E E₂ p)) →
        A (toSectionChartSobolevSpace hc ψ T ρ hρ β r σ) =
          toSectionChartSobolevSpace hc ψ T ρ hρ β 0 σ') →
      ∀ p x, ⟪b.externalTensor b₂ p, sectionChartSobolevToLpSection (μ.prod ν) hc ψ T ρ hρ β
          (hμ.prod hν) hψ hρψ le_rfl (A x)⟫_ℂ =
        a p.1 * a₂ p.2 * ⟪b.externalTensor b₂ p, sectionChartSobolevToLpSection (μ.prod ν) hc ψ T
          ρ hρ β (hμ.prod hν) hψ hρψ hr x⟫_ℂ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro A hA p x
  -- Both sides are continuous in `x`, so it suffices to compare them on pure tensors `s ⊠ u`.
  have key := ext_toSectionChartSobolevSpace_of_forall_eq_tmul (he := hc) (ψ := ψ) (t := T) (ρ := ρ)
    (hρ := hρ) (b := β) (s := r)
    (f := innerSL ℂ (b.externalTensor b₂ p) ∘L
      sectionChartSobolevToLpSection (μ.prod ν) hc ψ T ρ hρ β (hμ.prod hν) hψ hρψ le_rfl ∘L A)
    (g := (a p.1 * a₂ p.2) • (innerSL ℂ (b.externalTensor b₂ p) ∘L
      sectionChartSobolevToLpSection (μ.prod ν) hc ψ T ρ hρ β (hμ.prod hν) hψ hρψ hr))
    fun σ s u hσ ↦ ?_
  · simpa using congr($key x)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hA σ (((A₁ s).externalTensorComplex (A₂ u)).prodEuclideanChartedSpace) s u hσ
      (fun q ↦ by simp)]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace]
  rw [ContMDiffSection.toLp_eq_prodTmul (A₁ s) (A₂ u) _ (fun q ↦ by simp),
    ContMDiffSection.toLp_eq_prodTmul s u σ hσ, HilbertBasis.externalTensor_apply,
    LpSection.inner_prodTmul, LpSection.inner_prodTmul, hA₁, hA₂, smul_eq_mul]
  ring

/-- **The weighted coordinates are bounded by the Sobolev norm.** On compact `M` and `N`, let
`P : Γ(E) → Γ(E)` and `Q : Γ(E₂) → Γ(E₂)` be classical pseudodifferential operators of orders
`m, m₂ ≥ 0`, diagonalized by Hilbert bases `b` of `L²(E, μ)` and `b₂` of `L²(E₂, ν)` with real
eigenvalues: `⟪bᵢ, [P s]⟫ = λᵢ ⟪bᵢ, [s]⟫` and `⟪b₂ⱼ, [Q u]⟫ = μⱼ ⟪b₂ⱼ, [u]⟫` for all smooth
sections. Read sections of `E ⊠ E₂` with chart and frame data of `M × N` whose cutoffs add up to
`1` and whose frame cutoffs equal `1` over them. For `r ≥ max m m₂` there is `C ≥ 0` such that
every `x ∈ H^r(M × N; E ⊠ E₂)` has

`∑ᵢⱼ (λᵢ² + μⱼ²) |⟪bᵢ ⊠ b₂ⱼ, J x⟫|² ≤ (C ‖x‖_{H^r})²`,

where `J : H^r(M × N; E ⊠ E₂) → L²(E ⊠ E₂, μ ⊗ ν)` is the inclusion; the sum is
`‖(P ⊗ 1) x‖² + ‖(1 ⊗ Q) x‖²` in `L²`. So `J x` lies in the form domain of the operator with
eigenvalues `λᵢ² + μⱼ²` in the basis `b ⊠ b₂`, with form norm at most `C ‖x‖_{H^r}`. -/
theorem exists_forall_hasSum_sq_add_sq_mul_norm_inner_externalTensor_sq_le {m m₂ : ℝ}
    (hm : 0 ≤ m) (hm₂ : 0 ≤ m₂)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂) {lam : ι → ℝ} {mu : ι₂ → ℝ}
    (hb : ∀ i s, ⟪b i, ContMDiffSection.toLp 2 μ (P s)⟫_ℂ =
      lam i * ⟪b i, ContMDiffSection.toLp 2 μ s⟫_ℂ)
    (hb₂ : ∀ j u, ⟪b₂ j, ContMDiffSection.toLp 2 ν (Q u)⟫_ℂ =
      mu j * ⟪b₂ j, ContMDiffSection.toLp 2 ν u⟫_ℂ) {r : ℝ} (hmr : m ≤ r) (hm₂r : m₂ ≤ r) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ C, 0 ≤ C ∧ ∀ x : sectionChartSobolevSpace hc ψ T ρ hρ β r,
      ∃ q ≤ (C * ‖x‖) ^ 2, HasSum (fun p : ι × ι₂ ↦ (lam p.1 ^ 2 + mu p.2 ^ 2) *
        ‖⟪b.externalTensor b₂ p, sectionChartSobolevToLpSection (μ.prod ν) hc ψ T ρ hρ β
          (hμ.prod hν) hψ hρψ (hm.trans hmr) x⟫_ℂ‖ ^ 2) q := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- The amplifications `P ⊗ 1` and `1 ⊗ Q` from `H^r` to `H⁰`.
  obtain ⟨A, hA⟩ := exists_continuousLinearMap_toSectionChartSobolevSpace_eq_apply_tmul
    (hc₀ := hc) (ψ₀ := ψ) (T₀ := T) (ρ₀ := ρ) (hρ₀ := hρ) (b₀ := β) (hc₁ := hc) (ψ₁ := ψ)
    (T₁ := T) (ρ₁ := ρ) (hρ₁ := hρ) (b₁ := β) (F := E₂) hm hP hψ hρψ (hm.trans hmr)
    (by linarith) le_rfl
  obtain ⟨A₂, hA₂⟩ := exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_apply
    (hc₀ := hc) (ψ₀ := ψ) (T₀ := T) (ρ₀ := ρ) (hρ₀ := hρ) (b₀ := β) (hc₁ := hc) (ψ₁ := ψ)
    (T₁ := T) (ρ₁ := ρ) (hρ₁ := hρ) (b₁ := β) (E := E) hm₂ hQ hψ hρψ (hm.trans hmr)
    (by linarith) le_rfl
  set J₀ := sectionChartSobolevToLpSection (μ.prod ν) hc ψ T ρ hρ β (hμ.prod hν) hψ hρψ le_rfl
  -- Both are diagonal in the product basis, with the eigenvalues `λᵢ` and `μⱼ`.
  have h₁ := inner_externalTensor_apply_eq_mul (b := b) (b₂ := b₂) hμ hν hψ hρψ hb
    (A₂ := id) (a₂ := 1) (fun j u ↦ (one_mul _).symm) (hm.trans hmr) A hA
  have h₂ := inner_externalTensor_apply_eq_mul (b := b) (b₂ := b₂) hμ hν hψ hρψ
    (A₁ := id) (a := 1) (fun i s ↦ (one_mul _).symm) hb₂ (hm.trans hmr) A₂ hA₂
  refine ⟨‖J₀ ∘L A‖ + ‖J₀ ∘L A₂‖, by positivity,
    fun x ↦ ⟨‖J₀ (A x)‖ ^ 2 + ‖J₀ (A₂ x)‖ ^ 2, ?_, ?_⟩⟩
  · have e₁ : ‖J₀ (A x)‖ ≤ ‖J₀ ∘L A‖ * ‖x‖ := (J₀ ∘L A).le_opNorm x
    have e₂ : ‖J₀ (A₂ x)‖ ≤ ‖J₀ ∘L A₂‖ * ‖x‖ := (J₀ ∘L A₂).le_opNorm x
    have := norm_nonneg (J₀ (A x))
    have := norm_nonneg (J₀ (A₂ x))
    have := norm_nonneg x
    nlinarith
  -- By Parseval, the squared norms of `(P ⊗ 1) x` and `(1 ⊗ Q) x` are the sums of the squared
  -- coordinates, which are those of `x` multiplied by `λᵢ` and `μⱼ`.
  convert ((b.externalTensor b₂).hasSum_norm_inner_sq (J₀ (A x))).add
    ((b.externalTensor b₂).hasSum_norm_inner_sq (J₀ (A₂ x))) using 1
  funext p
  rw [h₁, h₂]
  simp only [Pi.one_apply, mul_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- **The truncation estimate on `H^r(M × N; E ⊠ E₂)`.** On compact `M` and `N`, let
`P : Γ(E) → Γ(E)` and `Q : Γ(E₂) → Γ(E₂)` be classical pseudodifferential operators of orders
`m, m₂ ≥ 0`, diagonalized by Hilbert bases `b` of `L²(E, μ)` and `b₂` of `L²(E₂, ν)` with real
eigenvalues: `⟪bᵢ, [P s]⟫ = λᵢ ⟪bᵢ, [s]⟫` and `⟪b₂ⱼ, [Q u]⟫ = μⱼ ⟪b₂ⱼ, [u]⟫` for all smooth
sections.
Read sections of `E ⊠ E₂` with chart and frame data of `M × N` whose cutoffs add up to `1` and
whose frame cutoffs equal `1` over them. For `r ≥ max m m₂` there is `C ≥ 0` such that for all
`R > 0` and `x ∈ H^r(M × N; E ⊠ E₂)`,

`‖J x - Π_R (J x)‖ ≤ C / R * ‖x‖_{H^r}`,

where `J : H^r(M × N; E ⊠ E₂) → L²(E ⊠ E₂, μ ⊗ ν)` is the inclusion and
`Π_R = (b ⊠ b₂).projection {(i, j) | λᵢ² + μⱼ² ≤ R²}`. -/
theorem exists_norm_sub_projection_externalTensor_apply_le {m m₂ : ℝ} (hm : 0 ≤ m) (hm₂ : 0 ≤ m₂)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂) {lam : ι → ℝ} {mu : ι₂ → ℝ}
    (hb : ∀ i s, ⟪b i, ContMDiffSection.toLp 2 μ (P s)⟫_ℂ =
      lam i * ⟪b i, ContMDiffSection.toLp 2 μ s⟫_ℂ)
    (hb₂ : ∀ j u, ⟪b₂ j, ContMDiffSection.toLp 2 ν (Q u)⟫_ℂ =
      mu j * ⟪b₂ j, ContMDiffSection.toLp 2 ν u⟫_ℂ) {r : ℝ} (hmr : m ≤ r) (hm₂r : m₂ ≤ r) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ C, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x : sectionChartSobolevSpace hc ψ T ρ hρ β r,
      ‖sectionChartSobolevToLpSection (μ.prod ν) hc ψ T ρ hρ β (hμ.prod hν) hψ hρψ
          (hm.trans hmr) x -
        (b.externalTensor b₂).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R ^ 2}
          (sectionChartSobolevToLpSection (μ.prod ν) hc ψ T ρ hρ β (hμ.prod hν) hψ hρψ
            (hm.trans hmr) x)‖ ≤ C / R * ‖x‖ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  obtain ⟨C, hC, hx⟩ := exists_forall_hasSum_sq_add_sq_mul_norm_inner_externalTensor_sq_le
    (b := b) (b₂ := b₂) (T := T) (hρ := hρ) (β := β)
    hμ hν hψ hρψ hm hm₂ hP hQ hb hb₂ hmr hm₂r
  refine ⟨C, hC, fun R hR x ↦ ?_⟩
  obtain ⟨q, hq, hsum⟩ := hx x
  -- The coordinates of `x - Π_R x` live where `λᵢ² + μⱼ² > R²`.
  have h := (b.externalTensor b₂).mul_norm_apply_sub_apply_projection_le_of_hasSum
    (fun p ↦ by positivity) (ContinuousLinearMap.id ℂ _) hR.le (by positivity) hsum hq
  rw [div_mul_eq_mul_div, le_div_iff₀ hR, mul_comm]
  calc _ ≤ ‖ContinuousLinearMap.id ℂ
          (LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 (μ.prod ν))‖ *
        (C * ‖x‖) := by simpa using h
    _ ≤ 1 * (C * ‖x‖) := by gcongr; exact ContinuousLinearMap.norm_id_le
    _ = C * ‖x‖ := one_mul _

/-- **Approximation of bounded operators by truncations in a product eigenbasis.** In the setting
of `TauCeti.exists_norm_sub_projection_externalTensor_apply_le`, there is a constant `C` such that
every bounded linear map `S : L²(E ⊠ E₂, μ ⊗ ν) → X` into a seminormed complex vector space
satisfies, for all `R > 0`,

`‖S ∘ J - S ∘ Π_R ∘ J‖ ≤ C ‖S‖ / R`

in the operator norm from `H^r(M × N; E ⊠ E₂)`, where `J` is the inclusion into `L²` and
`Π_R = (b ⊠ b₂).projection {(i, j) | λᵢ² + μⱼ² ≤ R²}`. So the truncations `S ∘ Π_R ∘ J` converge
to `S ∘ J` in operator norm as `R → ∞`. -/
theorem exists_norm_comp_sub_comp_projection_externalTensor_comp_le {m m₂ : ℝ}
    (hm : 0 ≤ m) (hm₂ : 0 ≤ m₂)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂) {lam : ι → ℝ} {mu : ι₂ → ℝ}
    (hb : ∀ i s, ⟪b i, ContMDiffSection.toLp 2 μ (P s)⟫_ℂ =
      lam i * ⟪b i, ContMDiffSection.toLp 2 μ s⟫_ℂ)
    (hb₂ : ∀ j u, ⟪b₂ j, ContMDiffSection.toLp 2 ν (Q u)⟫_ℂ =
      mu j * ⟪b₂ j, ContMDiffSection.toLp 2 ν u⟫_ℂ) {r : ℝ} (hmr : m ≤ r) (hm₂r : m₂ ≤ r)
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ C, ∀ (S : LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 (μ.prod ν) →L[ℂ] X)
      (R : ℝ), 0 < R →
      ‖S ∘L sectionChartSobolevToLpSection (μ.prod ν) hc ψ T ρ hρ β (hμ.prod hν) hψ hρψ
          (hm.trans hmr) -
        S ∘L (b.externalTensor b₂).projection {p | lam p.1 ^ 2 + mu p.2 ^ 2 ≤ R ^ 2} ∘L
          sectionChartSobolevToLpSection (μ.prod ν) hc ψ T ρ hρ β (hμ.prod hν) hψ hρψ
            (hm.trans hmr)‖ ≤ C * ‖S‖ / R := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  obtain ⟨C, hC, hx⟩ := exists_norm_sub_projection_externalTensor_apply_le
    (b := b) (b₂ := b₂) (T := T) (hρ := hρ) (β := β)
    hμ hν hψ hρψ hm hm₂ hP hQ hb hb₂ hmr hm₂r
  refine ⟨C, fun S R hR ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_sub]
  calc _ ≤ ‖S‖ * (C / R * ‖x‖) := (S.le_opNorm _).trans (by gcongr; exact hx R hR x)
    _ = C * ‖S‖ / R * ‖x‖ := by ring

end TauCeti
