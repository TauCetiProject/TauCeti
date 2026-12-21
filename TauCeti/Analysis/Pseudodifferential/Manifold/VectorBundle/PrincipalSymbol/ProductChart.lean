/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Prod
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Principal symbols of the product-chart approximations of `P ⊗ 1` and `1 ⊗ Q`

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts `c = e.prodEuclidean e'` (`TauCeti.prodEuclideanChartedSpace`). A chart term
`Op_e(a)` of an operator `P : Γ(E₀) → Γ(E₁)` on `M`, localized on `N` by a cutoff `θ` in a chart
`e'`, acts on sections of the external tensor products `E₀ ⊠ F → E₁ ⊠ F` over `M × N`. Its
classical approximation `Q_ε` is the chart quantization in `c`, in the frames `t₀ ⊠ τ`, `t₁ ⊠ τ`
and with the product cutoffs `φ ⊠ θ`, `ψ ⊠ θ'`, of the lift of `a ⊗ 1` along the first coordinate
`P₁` of `ℝⁿ⁺ⁿ'`, cut off near the axis `P₁ ζ = 0` (`TauCeti.ClassicalSymbol.conicLift`). By
`TauCeti.exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le`, `Q_ε`
is `O(ε ^ m)` close to the chart term on finite sums of pure tensors.

This file computes the principal symbol of `Q_ε`. At a covector `ζ` of `M × N` at `p = (x, y)`,
with components `ξ` on `M` and `η` on `N` (`TauCeti.prodCotangentFst`,
`TauCeti.prodCotangentSnd`) and frequencies `ξₑ` and `ηₑ'` in the charts `e` and `e'`,

`σ_m(Q_ε)(p, ζ) = θ(y) θ'(y) χ(‖ξₑ‖² / (ε² (‖ξₑ‖² + ‖ηₑ'‖²))) · σ_m(Op_e(a))(x, ξ) ⊗ 1`

(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor`), where
`θ` and `θ'` are read on `N` and vanish off the chart source of `e'`. So the principal symbol of
the approximation is the principal symbol of the chart term lifted to `M × N`
(`TauCeti.sectionLiftFstCotangentSymbol`), times a real scalar: the conic cutoff in the chart
frequencies, which vanishes where `‖ξₑ‖² ≤ ε² (‖ξₑ‖² + ‖ηₑ'‖²) / 4`, near the covectors with
`ξ = 0`
(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_eq_zero`);
the principal symbol is the uncut lift `θ(y) θ'(y) · σ_m(Op_e(a))(x, ξ) ⊗ 1` on the cone
`ε² (‖ξₑ‖² + ‖ηₑ'‖²) ≤ 2 ‖ξₑ‖²` with `ξ ≠ 0`
(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_of_le`). The
same holds for the chart terms of `1 ⊗ Q`, with the lift from the second factor and
the cutoff in `‖ηₑ'‖² / (ε² (‖ξₑ‖² + ‖ηₑ'‖²))`
(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor`).

Summing over the charts `eᵢ` of `P` and cutoffs `θⱼ` in charts of `N`: if the principal symbol of
each chart term is a real multiple `ρᵢ(x) s(x, ξ)` of one function `s`, then the sum of the
approximations has principal symbol `c(p, ζ) · s(x, ξ) ⊗ 1` with the real scalar
`c = ∑ᵢ ∑ⱼ ρᵢ θⱼ θ'ⱼ χ(…)`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`, and
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor` for
`1 ⊗ Q`). For nonnegative `ρᵢ` and `θⱼ θ'ⱼ` the scalar is nonnegative, since `χ ≥ 0`. Blocks of
`c₁ σ_P` and `c₂ σ_Q` with nonnegative scalars are the form to which the positivity of rescaled
external product blocks relative to the uncut block applies
(`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left`). That
positivity needs, at every nonzero covector `ζ`, one of the two scalars to be positive on a nonzero
component. For weights with compact support in their charts and positive somewhere at every point,
this holds once `ε` is small, uniformly in the conic cutoff
(`TauCeti.exists_pos_forall_sum_sum_conicCutoff_pos_or_sum_sum_conicCutoff_pos`): where the
frequency of `ξ` is small against that of `η` in one pair of charts, it is small in every pair, up
to constants comparing the charts on the compact supports.

The cones of the cutoffs are cones in the chart frequencies, which change from chart to chart. They
are compared with cones `q₂(y, η) ≤ q₁(x, ξ)` defined by weights on the cotangent bundles, such as
the squared lengths of covectors for Riemannian metrics on `M` and `N`, which are the cones of the
cut-off external product `TauCeti.sectionExternalProductCotangentSymbol`. Over the supports of the
cutoffs the chart frequencies are comparable with the weights
(`TauCeti.exists_pos_forall_le_mul_norm_toDual_symm_comp_inverse_mvfderiv_rpow`,
`TauCeti.exists_pos_forall_norm_toDual_symm_comp_inverse_mvfderiv_rpow_le_mul`), so there is
`ε₀ > 0` such that for `0 < |ε| ≤ ε₀` every conic cutoff in the sum over the charts is `1` wherever
its term contributes on the cone `q₂ ≤ q₁`. There the sum of the approximations of `P ⊗ 1` has
principal symbol `(∑ⱼ θⱼ θ'ⱼ) · σ_m(∑ᵢ Op_{eᵢ}(aᵢ)) ⊗ 1`, with no conic cutoff left
(`exists_pos_sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`),
and on the cone `q₁ ≤ q₂` that of `1 ⊗ Q` is the uncut lift
`(∑ᵢ θᵢ θ'ᵢ) · 1 ⊗ σ_m(∑ⱼ Op_{e'ⱼ}(bⱼ))`
(`exists_pos_sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`).
When the `θ'ⱼ` are `1` on the supports of the `θⱼ` and the `θⱼ` add up to `1`, and likewise for
the `θᵢ`, the scalars are `1` on these cones, as are the two cutoffs of the cut-off external
product.

For `0 < |ε| ≤ 1`, in each pair of charts the larger of `‖ξₑᵢ‖²` and `‖ηₑ'ⱼ‖²` is at least half
their sum, so one of the two cutoffs is `1`. So at a nonzero covector `c₁ > 0` with `ξ ≠ 0` or
`c₂ > 0` with `η ≠ 0`, for weights `uᵢⱼ`, `vᵢⱼ ≥ 0` positive on one pair of charts around `p`
(`TauCeti.prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos`).
For common weights `wᵢⱼ`, `c₁ + c₂ ≥ ∑ᵢ ∑ⱼ wᵢⱼ`
(`TauCeti.sum_sum_le_sum_sum_mul_conicCutoff_add_sum_sum_mul_conicCutoff`). For `σ_P`, `σ_Q`
bijective off zero, a block of these sums with principal symbols `c₁ σ_P ⊗ 1`, `-c₂ 1 ⊗ σ_Q†`,
`c₂ 1 ⊗ σ_Q`, `c₁ σ_P† ⊗ 1` at `ζ` is positive relative to the uncut block there
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos`, in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Block`).

The frequencies of a covector in a product chart are the blocks of its frequency in `c`
(`TauCeti.finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean`), so the conic cutoff
of `TauCeti.HomogeneousSymbol.conicLift` reads `χ(‖ξₑ‖² / (ε² (‖ξₑ‖² + ‖ηₑ'‖²)))`, and the frames
`t₀ ⊠ τ`, `t₁ ⊠ τ` read `σ(a) ⊗ 1` between pure tensors as `t₁⁻¹ σ(a) t₀ ⊗ τ⁻¹ τ`.

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor`,
  `TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor`: the
  principal symbol of one product-chart approximation.
* `..._rTensor_of_le`, `..._lTensor_of_le`: on the cone where the conic cutoff is `1`, they are
  the uncut lifts of the principal symbols of the chart terms.
* `..._rTensor_eq_zero`, `..._lTensor_eq_zero`: they vanish on the cone around the axis.
* `TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
  `TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`:
  the principal symbol of a sum of them, a real multiple of a lifted symbol.
* `TauCeti.exists_pos_forall_sum_sum_conicCutoff_pos_or_sum_sum_conicCutoff_pos`: for small `ε`,
  at every nonzero covector one of the scalars of the two sums is positive, on a nonzero
  component.
* `exists_pos_sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
  `exists_pos_sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`:
  for small `ε`, on the cones `q₂ ≤ q₁` and `q₁ ≤ q₂` of weights on the cotangent bundles, these
  sums have the uncut lifted principal symbols.
* `TauCeti.prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos`,
  `TauCeti.pos_and_prodCotangentFst_ne_zero_or_pos_and_prodCotangentSnd_ne_zero`: for `|ε| ≤ 1`,
  at a nonzero covector one of the scalars of `P ⊗ 1` and `1 ⊗ Q` is positive, on a nonzero
  component (`TauCeti.sum_sum_le_sum_sum_mul_conicCutoff_add_sum_sum_mul_conicCutoff`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (principal
  symbols of operators between bundles as functions on the cotangent bundle).
-/

public section

noncomputable section

open Bundle Set Function
open Bundle.Trivialization (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor)
open OpenPartialHomeomorph
  (sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem_symm_image)
open scoped ContDiff Manifold TensorProduct Distributions

namespace TauCeti

/-- The chain of comparisons behind the cones of the product-chart approximations: if
`b ^ k ≤ C' v`, `v ≤ u` and `u ≤ C a ^ k`, with `a > 0`, `0 ≤ C ≤ S`, `0 ≤ C' ≤ S'` and
`|ε| (1 + (S S') ^ (1 / k)) ≤ 1`, then a conic cutoff is `1` at `a² / (ε² (a² + b²))`. -/
private theorem conicCutoff_apply_div_eq_one_of_le_mul (χ : ConicCutoff)
    {k S S' C C' a b u v ε : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hCS : C ≤ S)
    (hC'S' : C' ≤ S') (ha : 0 < a) (hb : 0 ≤ b) (hbv : b ^ k ≤ C' * v) (hvu : v ≤ u)
    (hua : u ≤ C * a ^ k) (hε : ε ≠ 0) (hεD : |ε| ≤ (1 + (S * S') ^ k⁻¹)⁻¹) :
    χ (a ^ 2 / (ε ^ 2 * (a ^ 2 + b ^ 2))) = 1 := by
  have hCC : C' * C ≤ S * S' := by
    rw [mul_comm S]
    exact mul_le_mul hC'S' hCS hC (hC'.trans hC'S')
  refine χ.apply_div_eq_one_of_rpow_le hk
    (mul_nonneg (hC.trans hCS) (hC'.trans hC'S')) ha hb ?_ hε hεD
  calc b ^ k ≤ C' * v := hbv
    _ ≤ C' * u := mul_le_mul_of_nonneg_left hvu hC'
    _ ≤ C' * (C * a ^ k) := mul_le_mul_of_nonneg_left hua hC'
    _ ≤ S * S' * a ^ k := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg ha.le _)

section ProductChart

attribute [local instance] prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℝ (E₀ x)] [∀ x, Module ℂ (E₀ x)] [∀ x, TopologicalSpace (E₀ x)]
  [FiberBundle V₀ E₀] [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {F : N → Type*} [TopologicalSpace (TotalSpace G F)] [∀ y, AddCommGroup (F y)]
  [∀ y, Module ℂ (F y)] [∀ y, TopologicalSpace (F y)] [FiberBundle G F] [VectorBundle ℂ G F]
  {m : ℝ}

omit [T2Space M] [T2Space N] [∀ x, Module ℝ (E₀ x)] [VectorBundle ℝ V₀ E₀] [∀ x, Module ℝ (E₁ x)]
  [VectorBundle ℝ V₁ E₁] in
/-- Over the base sets, the frames `t₀ ⊠ τ` and `t₁ ⊠ τ` read the operator `r (A ⊗ 1)` of the
model fibres as `r t₁⁻¹ A t₀ ⊗ 1` on pure tensors. -/
private theorem externalTensor_symm_smul_mapL_id_continuousLinearMapAt_tmul
    (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
    (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
    (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ] {p : M × N}
    (hx₀ : p.1 ∈ t₀.baseSet) (hx₁ : p.1 ∈ t₁.baseSet) (hy : p.2 ∈ τ.baseSet) (r : ℝ)
    (A : V₀ →L[ℂ] V₁) (v : E₀ p.1) (w : F p.2) :
    (t₁.externalTensor ℂ τ).symm p ((r • ProjectiveTensor.mapL A (ContinuousLinearMap.id ℂ G))
        ((t₀.externalTensor ℂ τ).continuousLinearMapAt ℂ p
          (v ⊗ₜ[ℂ] w : ExternalTensor ℂ E₀ F p))) =
      (((r : ℂ) • t₁.symm p.1 (A (t₀.continuousLinearMapAt ℂ p.1 v))) ⊗ₜ[ℂ] w :
        ExternalTensor ℂ E₁ F p) := by
  have hp : p ∈ (t₁.externalTensor ℂ τ).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hx₁, hy⟩
  rw [smul_apply, ← (t₁.externalTensor ℂ τ).symmL_apply (R := ℂ) hp, ← Complex.coe_smul,
    map_smul, (t₁.externalTensor ℂ τ).symmL_apply hp,
    Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hx₀, hy⟩,
    ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    Trivialization.externalTensor_symm_apply_tmul ⟨hx₁, hy⟩, ← τ.symmL_apply (R := ℂ) hy,
    τ.symmL_continuousLinearMapAt hy, ExternalTensor.smul_tmul']

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]

/-- **The principal symbol of the product-chart approximation of a chart term of `P ⊗ 1`.** Let
`Q_ε` be the chart quantization in the product chart `e.prodEuclidean e'` and the frames
`t₀ ⊠ τ`, `t₁ ⊠ τ`, with cutoffs `φ ⊠ θ` and `ψ ⊠ θ'`, of the lift of `a ⊗ 1` along the first
coordinate, cut off near the axis (`TauCeti.ClassicalSymbol.conicLift`). At a covector `ζ` of
`M × N` at `p`, with components `ξ` and `η` and frequencies `ξₑ` and `ηₑ'` in the charts `e`
and `e'`,

`σ_m(Q_ε)(p, ζ) = θ(p.2) θ'(p.2) χ(‖ξₑ‖² / (ε² (‖ξₑ‖² + ‖ηₑ'‖²))) · σ_m(Op_e(a))(p.1, ξ) ⊗ 1`,

where `θ`, `θ'` are read on `N` (`OpenPartialHomeomorph.cutoffPullback`) and `Op_e(a)` is the chart
quantization of `a` on `M` with cutoffs `φ`, `ψ`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
    (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
    (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ]
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) (θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (hΦ : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' φ θ) ⊆
      (t₁.externalTensor ℂ τ).baseSet)
    (hΨ : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' ψ θ') ⊆
      (t₀.externalTensor ℂ τ).baseSet)
    (a : ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        hΦ hΨ
        ((a.rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((e'.cutoffPullback he' θ 1 p.2 * e'.cutoffPullback he' θ' 1 p.2 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2))) : ℝ) : ℂ) •
        sectionLiftFstCotangentSymbol F
          (sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a))
          p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  refine ExternalTensor.linearMap_ext fun v w ↦ ?_
  rw [LinearMap.smul_apply, sectionLiftFstCotangentSymbol_tmul]
  by_cases hp : p ∈ (e.prodEuclidean e').source
  swap
  · -- Off the product chart source both sides vanish.
    rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem
      _ _ _ _ _ _ _ _ hp]
    simp only [OpenPartialHomeomorph.prodEuclidean_source, mem_prod, not_and_or] at hp
    rcases hp with hx | hy
    · simp [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem
        he _ _ _ _ _ _ _ hx]
    · simp [OpenPartialHomeomorph.cutoffPullback_apply_of_notMem he' _ _ hy]
  have hx : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  -- Read both principal symbols in the charts; the frequency in the product chart has the
  -- frequencies of `ξ` and `η` as its blocks.
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _ _
      hp,
    OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization he _ _ _ _ _ _ _
      hx.1,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he' _ hx.2,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he' _ hx.2,
    ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_rTensor,
    EuclideanSpace.norm_sq_eq_add_norm_sq_finAddEquivProd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.fstL_apply,
    EuclideanSpace.fst_finAddLinearIsometryEquivProd,
    finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean
      (IsManifold.maximalAtlas_subset_of_le (by simp) he)
      (IsManifold.maximalAtlas_subset_of_le (by simp) he') hp ζ,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply, OpenPartialHomeomorph.prodEuclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  by_cases h0 : φ (e p.1) * ψ (e p.1) * (θ (e' p.2) * θ' (e' p.2)) = 0
  · rw [show φ (e p.1) * θ (e' p.2) * (ψ (e p.1) * θ' (e' p.2)) = 0 by linear_combination h0]
    rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  -- Where the cutoffs do not vanish, `p` lies over the base sets of the frames.
  have hx₁ : p.1 ∈ t₁.baseSet :=
    hφ ⟨e p.1, subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul h0)), e.left_inv hx.1⟩
  have hy : p.2 ∈ τ.baseSet := by
    have := OpenPartialHomeomorph.mem_of_prodEuclideanCutoff_ne_zero hΦ hp
      (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
        (left_ne_zero_of_mul (right_ne_zero_of_mul h0)))
    rw [Trivialization.baseSet_externalTensor] at this
    exact this.2
  rw [externalTensor_symm_smul_mapL_id_continuousLinearMapAt_tmul t₀ t₁ τ
      (hψ ⟨e p.1, subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h0)),
        e.left_inv hx.1⟩) hx₁ hy,
    ← ExternalTensor.smul_tmul', ← ExternalTensor.smul_tmul', smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **Away from the axis, the approximation of a chart term of `P ⊗ 1` has the uncut principal
symbol.** At a point `p = (x, y)` of the source of the product chart, on the cone
`ε² (‖ξₑ‖² + ‖ηₑ'‖²) ≤ 2 ‖ξₑ‖²` of covectors `ζ` whose component `ξ` on `M` is nonzero, the
principal symbol of `Q_ε` is `θ(e' y) θ'(e' y) σ_m(Op_e(a))(x, ξ) ⊗ 1`. For `ε ^ 2 ≤ 1` this cone
contains the covectors with `‖ηₑ'‖ ≤ ‖ξₑ‖`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_of_le
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
    (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
    (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ]
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ : e'.symm '' tsupport θ ⊆ τ.baseSet) (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet)
    (a : ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hξ : prodCotangentFst p ζ ≠ 0)
    (hle : ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2) ≤
      2 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ')
        ((a.rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e' p.2) * θ' (e' p.2) : ℝ) : ℂ) • sectionLiftFstCotangentSymbol F
        (sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a)) p
          ζ := by
  have hp' : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  have hξ' := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he) hp'.1 hξ)
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    he he' t₀ t₁ τ hφ hψ θ θ'
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ') a χ f hε hR p ζ,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he' _ hp'.2,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he' _ hp'.2,
    χ.apply_eq_one_of_one_div_two_le, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Near the axis, the approximation of a chart term of `P ⊗ 1` has principal symbol `0`.** On
the cone `4 ‖ξₑ‖² ≤ ε² (‖ξₑ‖² + ‖ηₑ'‖²)` around the covectors with `ξ = 0`, the principal symbol
of `Q_ε` vanishes. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_eq_zero
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
    (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
    (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ]
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ : e'.symm '' tsupport θ ⊆ τ.baseSet) (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet)
    (a : ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ}
    (hle : 4 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 ≤
      ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2)) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ')
        ((a.rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ = 0 := by
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    he he' t₀ t₁ τ hφ hψ θ θ'
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ') a χ f hε hR p ζ,
    χ.apply_eq_zero_of_le_one_div_four
      (div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)), mul_zero,
    Complex.ofReal_zero, zero_smul]

/-- **The principal symbol of the sum of the product-chart approximations of `P ⊗ 1`.** Let
`∑ᵢ Op_{eᵢ}(aᵢ)` be a finite sum of chart quantizations on `M` whose principal symbols are real
multiples `ρᵢ(x) s(x, ξ)` of one function `s` on the cotangent bundle of `M`, and let `θⱼ`, `θ'ⱼ`
be cutoffs in charts `e'ⱼ` of `N`. Then the sum over `i` and `j` of the product-chart
approximations `Q_{ε,ij}` of the chart terms `Op_{eᵢ}(aᵢ) ⊗ θⱼ` has principal symbol

`σ_m(∑ᵢ ∑ⱼ Q_{ε,ij})(p, ζ) = c(p, ζ) · s(p.1, ξ) ⊗ 1`,
`c = ∑ᵢ ∑ⱼ ρᵢ(p.1) θⱼ(p.2) θ'ⱼ(p.2) χ(‖ξₑᵢ‖² / (ε² (‖ξₑᵢ‖² + ‖ηₑ'ⱼ‖²)))`,

a real multiple of the lift of `s` (`TauCeti.sectionLiftFstCotangentSymbol`). For `ρᵢ ≥ 0` and
`θⱼ θ'ⱼ ≥ 0` the scalar `c` is nonnegative. -/
theorem sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : ι → Trivialization V₀ (π V₀ E₀)) [∀ i, MemTrivializationAtlas (t₀ i)]
    (t₁ : ι → Trivialization V₁ (π V₁ E₁)) [∀ i, MemTrivializationAtlas (t₁ i)]
    (τ : κ → Trivialization G (π G F)) [∀ j, MemTrivializationAtlas (τ j)]
    {φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ i, (e i).symm '' tsupport (φ i) ⊆ (t₁ i).baseSet)
    (hψ : ∀ i, (e i).symm '' tsupport (ψ i) ⊆ (t₀ i).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ j, (e' j).symm '' tsupport (θ j) ⊆ (τ j).baseSet)
    (hθ' : ∀ j, (e' j).symm '' tsupport (θ' j) ⊆ (τ j).baseSet)
    (a : ι → ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {ρ : ι → M → ℝ}
    (hs : ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i) (t₀ i)
      (t₁ i) (φ i) (ψ i) (hφ i) (hψ i) (a i)) x ξ = (ρ i x : ℂ) • s x ξ)
    (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m (∑ i, ∑ j,
      ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
        ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hφ i) (hθ j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hψ i) (hθ' j))
        (((a i).rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((∑ i, ∑ j, ρ i p.1 * ((e' j).cutoffPullback (he' j) (θ j) 1 p.2 *
          (e' j).cutoffPullback (he' j) (θ' j) 1 p.2 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) : ℝ) : ℂ) •
        sectionLiftFstCotangentSymbol F s p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  rw [sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  simp only [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_sum _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor (he i) (he' j)
    (t₀ i) (t₁ i) (τ j) (hφ i) (hψ i) (θ j) (θ' j)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hφ i) (hθ j))
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hψ i) (hθ' j))]
  refine ExternalTensor.linearMap_ext fun v w ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, sectionLiftFstCotangentSymbol_tmul,
    sectionLiftFstCotangentSymbol_tmul, hs, LinearMap.smul_apply, ← ExternalTensor.smul_tmul',
    smul_smul]
  congr 1
  push_cast
  ring

/-- One term of
`exists_pos_sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`: if
`q₁ ≤ C ‖ξₑ‖ ^ k` over `e⁻¹(supp φ)` and `‖ηₑ'‖ ^ k ≤ C' q₂` over `e'⁻¹(supp θ)`, then for
`|ε| (1 + (S S') ^ (1 / k)) ≤ 1` the approximation of the chart term has the uncut principal symbol
on the cone `q₂ ≤ q₁`. -/
private theorem
    sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_of_weight_le
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
    (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
    (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ]
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ : e'.symm '' tsupport θ ⊆ τ.baseSet) (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet)
    (a : ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {k S S' C C' : ℝ} (hk : 0 < k) (hC0 : 0 ≤ C) (hC'0 : 0 ≤ C') (hCS : C ≤ S) (hC'S' : C' ≤ S')
    {q₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → ℝ}
    (hC : ∀ x ∈ e.symm '' tsupport φ, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ,
      q₁ x ξ ≤ C * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)‖ ^ k)
    (hC' : ∀ y ∈ e'.symm '' tsupport θ, ∀ η : TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ,
      ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
        (η.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' y).inverse)‖ ^ k ≤ C' * q₂ y η)
    (hεD : |ε| ≤ (1 + (S * S') ^ k⁻¹)⁻¹) {p : M × N}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ}
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ')
        ((a.rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((e'.cutoffPullback he' θ 1 p.2 * e'.cutoffPullback he' θ' 1 p.2 : ℝ) : ℂ) •
        sectionLiftFstCotangentSymbol F
          (sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a))
          p ζ := by
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor he he' t₀ t₁ τ
    hφ hψ θ θ' (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ')]
  -- Either the lifted principal symbol vanishes, or the conic cutoff is `1`.
  set c := e'.cutoffPullback he' θ 1 p.2 * e'.cutoffPullback he' θ' 1 p.2
  by_cases hc : c = 0
  · simp [hc]
  by_cases h0 : p.1 ∉ e.symm '' tsupport φ ∨ prodCotangentFst p ζ = 0
  · rw [show sectionLiftFstCotangentSymbol F (sectionClassicalPrincipalSymbol m
        (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a)) p ζ = 0 by
      rw [sectionLiftFstCotangentSymbol_def]
      rcases h0 with hx | hξ
      · rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem_symm_image he t₀ t₁
          φ ψ hφ hψ a hx, LinearMap.rTensor_zero]
        -- The two zero maps differ only in writing the fibres as `ExternalTensor ℂ E F p` or
        -- `E p.1 ⊗[ℂ] F p.2`, which `rfl` unfolds.
        rfl
      · rw [hξ, sectionClassicalPrincipalSymbol_zero_covector, LinearMap.rTensor_zero]
        rfl, smul_zero, smul_zero]
  obtain ⟨hx, hξ⟩ := not_or.1 h0
  rw [not_not] at hx
  -- Over the supports of the cutoffs, `‖ηₑ'‖ ^ k ≤ C' q₂ ≤ C' q₁ ≤ C' C ‖ξₑ‖ ^ k`, so the conic
  -- cutoff is `1`.
  have hy : p.2 ∈ e'.symm '' tsupport θ :=
    OpenPartialHomeomorph.tsupport_cutoffPullback_subset he' θ 1
      (subset_tsupport _ (left_ne_zero_of_mul hc))
  have hξ' := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he)
    (e.symm_image_tsupport_subset_source φ hx) hξ)
  rw [conicCutoff_apply_div_eq_one_of_le_mul χ hk hC0 hC'0 hCS hC'S' hξ' (norm_nonneg _)
    (hC' p.2 hy _) hle (hC p.1 hx _) hε hεD, mul_one]

/-- **For small `ε`, the sum of the approximations of the chart terms of `P ⊗ 1` has the uncut
principal symbol on the cone `q₂ ≤ q₁`.** Let `∑ᵢ Op_{eᵢ}(aᵢ)` be a finite sum of chart
quantizations on `M`, `θⱼ`, `θ'ⱼ` cutoffs in charts `e'ⱼ` of `N`, and `q₁`, `q₂` smooth positively
homogeneous functions of a common degree `k > 0` on the cotangent bundles of `M` and `N`, with `q₂`
positive at nonzero covectors, such as the squared lengths `|ξ|²`, `|η|²` of covectors for
Riemannian metrics. There is `ε₀ > 0` such that for every conic cutoff `χ`, frequency cutoff,
`0 < |ε| ≤ ε₀` and `R ≥ 1`, at every covector `ζ = (ξ, η)` of `M × N` at `p = (x, y)` with
`q₂(y, η) ≤ q₁(x, ξ)`,

`σ_m(∑ᵢ ∑ⱼ Q_{ε,ij})(p, ζ) = (∑ⱼ θⱼ(y) θ'ⱼ(y)) · σ_m(∑ᵢ Op_{eᵢ}(aᵢ))(x, ξ) ⊗ 1`,

with `θⱼ`, `θ'ⱼ` read on `N` (`OpenPartialHomeomorph.cutoffPullback`). So on this cone no conic
cutoff remains in the scalar `c` of
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`. When
the `θ'ⱼ` are `1` on the supports of the `θⱼ` and the `θⱼ` add up to `1` on `N`, the scalar is `1`
and the principal symbol is the lift of that of `∑ᵢ Op_{eᵢ}(aᵢ)`. -/
theorem
    exists_pos_sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : ι → Trivialization V₀ (π V₀ E₀)) [∀ i, MemTrivializationAtlas (t₀ i)]
    (t₁ : ι → Trivialization V₁ (π V₁ E₁)) [∀ i, MemTrivializationAtlas (t₁ i)]
    (τ : κ → Trivialization G (π G F)) [∀ j, MemTrivializationAtlas (τ j)]
    {φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ i, (e i).symm '' tsupport (φ i) ⊆ (t₁ i).baseSet)
    (hψ : ∀ i, (e i).symm '' tsupport (ψ i) ⊆ (t₀ i).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ j, (e' j).symm '' tsupport (θ j) ⊆ (τ j).baseSet)
    (hθ' : ∀ j, (e' j).symm '' tsupport (θ' j) ⊆ (τ j).baseSet)
    (a : ι → ClassicalSymbol n V₀ V₁ m) {k : ℝ} (hk : 0 < k)
    {q₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → ℝ}
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n M k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n' N k)
    (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n')))
      {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R), |ε| ≤ ε₀ → ∀ (p : M × N)
      (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ),
      q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ) →
      haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M)
        (N := N) ∞
      sectionClassicalPrincipalSymbol m (∑ i, ∑ j,
        ((e i).prodEuclidean (e' j)).sectionChartQuantization
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
          ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
          ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
          ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hφ i) (hθ j))
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hψ i) (hθ' j))
          (((a i).rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
            (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
              ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
        ((∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 p.2 *
            (e' j).cutoffPullback (he' j) (θ' j) 1 p.2 : ℝ) : ℂ) •
          sectionLiftFstCotangentSymbol F (sectionClassicalPrincipalSymbol m
            (∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i) (hφ i) (hψ i)
              (a i))) p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  -- The weights are comparable with the chart frequencies over the supports of the cutoffs.
  choose C hC0 hC using fun i ↦
    exists_pos_forall_le_mul_norm_toDual_symm_comp_inverse_mvfderiv_rpow hq₁ (he i)
    ((e i).isCompact_symm_image_tsupport (φ i)) ((e i).symm_image_tsupport_subset_source (φ i))
  choose C' hC'0 hC' using fun j ↦
    exists_pos_forall_norm_toDual_symm_comp_inverse_mvfderiv_rpow_le_mul hk.ne' hq₂ hq₂pos (he' j)
    ((e' j).isCompact_symm_image_tsupport (θ j)) ((e' j).symm_image_tsupport_subset_source (θ j))
  have hD : 0 ≤ (∑ i, C i) * ∑ j, C' j :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ (hC0 i).le) (Finset.sum_nonneg fun j _ ↦ (hC'0 j).le)
  refine ⟨(1 + ((∑ i, C i) * ∑ j, C' j) ^ k⁻¹)⁻¹,
    inv_pos.2 (by linarith [Real.rpow_nonneg hD k⁻¹]), fun χ f ε R hε hR hεD p ζ hle ↦ ?_⟩
  have hmem (i : ι) :=
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      (he i) (t₀ i) (t₁ i) (φ i) (ψ i) (hφ i) (hψ i) (a i)
  -- The right side is the double sum of the lifts of the principal symbols of the chart terms.
  have hlift : sectionLiftFstCotangentSymbol F (sectionClassicalPrincipalSymbol m
      (∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i) (hφ i) (hψ i)
        (a i))) p ζ = ∑ i, sectionLiftFstCotangentSymbol F (sectionClassicalPrincipalSymbol m
          ((e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i) (hφ i) (hψ i)
            (a i))) p ζ := by
    refine ExternalTensor.linearMap_ext fun v w ↦ ?_
    simp only [sectionLiftFstCotangentSymbol_tmul, LinearMap.sum_apply,
      sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ hmem i]
    exact TensorProduct.sum_tmul _ _ _
  rw [hlift, Finset.smul_sum,
    sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        _ _ _ _ _ _ _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_sum, Finset.sum_smul, sectionClassicalPrincipalSymbol_sum _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_of_weight_le
    (he i) (he' j) (t₀ i) (t₁ i) (τ j) (hφ i) (hψ i) (hθ j) (hθ' j) (a i) χ f hε hR hk (hC0 i).le
    (hC'0 j).le (Finset.single_le_sum (fun i _ ↦ (hC0 i).le) (Finset.mem_univ i))
    (Finset.single_le_sum (fun j _ ↦ (hC'0 j).le) (Finset.mem_univ j)) (hC i) (hC' j) hεD hle

end ProductChart

section Snd

attribute [local instance] prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace G₀ F₀)] [∀ y, AddCommGroup (F₀ y)]
  [∀ y, Module ℝ (F₀ y)] [∀ y, Module ℂ (F₀ y)] [∀ y, TopologicalSpace (F₀ y)]
  [FiberBundle G₀ F₀] [VectorBundle ℝ G₀ F₀] [VectorBundle ℂ G₀ F₀]
  [ContMDiffVectorBundle ∞ G₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace G₁ F₁)] [∀ y, AddCommGroup (F₁ y)]
  [∀ y, Module ℝ (F₁ y)] [∀ y, Module ℂ (F₁ y)] [∀ y, TopologicalSpace (F₁ y)]
  [FiberBundle G₁ F₁] [VectorBundle ℝ G₁ F₁] [VectorBundle ℂ G₁ F₁]
  [ContMDiffVectorBundle ∞ G₁ F₁ 𝓘(ℝ, CoordinateSpace n')]
  {m : ℝ}

omit [T2Space M] [T2Space N] [∀ y, Module ℝ (F₀ y)] [VectorBundle ℝ G₀ F₀] [∀ y, Module ℝ (F₁ y)]
  [VectorBundle ℝ G₁ F₁] in
/-- Over the base sets, the frames `t ⊠ τ₀` and `t ⊠ τ₁` read the operator `r (1 ⊗ B)` of the
model fibres as `1 ⊗ r τ₁⁻¹ B τ₀` on pure tensors. -/
private theorem externalTensor_symm_smul_mapL_id_left_continuousLinearMapAt_tmul
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
    (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁] {p : M × N}
    (hx : p.1 ∈ t.baseSet) (hy₀ : p.2 ∈ τ₀.baseSet) (hy₁ : p.2 ∈ τ₁.baseSet) (r : ℝ)
    (B : G₀ →L[ℂ] G₁) (v : E p.1) (w : F₀ p.2) :
    (t.externalTensor ℂ τ₁).symm p ((r • ProjectiveTensor.mapL (ContinuousLinearMap.id ℂ V) B)
        ((t.externalTensor ℂ τ₀).continuousLinearMapAt ℂ p
          (v ⊗ₜ[ℂ] w : ExternalTensor ℂ E F₀ p))) =
      (v ⊗ₜ[ℂ] ((r : ℂ) • τ₁.symm p.2 (B (τ₀.continuousLinearMapAt ℂ p.2 w))) :
        ExternalTensor ℂ E F₁ p) := by
  have hp : p ∈ (t.externalTensor ℂ τ₁).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hx, hy₁⟩
  rw [smul_apply, ← (t.externalTensor ℂ τ₁).symmL_apply (R := ℂ) hp, ← Complex.coe_smul,
    map_smul, (t.externalTensor ℂ τ₁).symmL_apply hp,
    Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hx, hy₀⟩,
    ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    Trivialization.externalTensor_symm_apply_tmul ⟨hx, hy₁⟩, ← t.symmL_apply (R := ℂ) hx,
    t.symmL_continuousLinearMapAt hx, ExternalTensor.tmul_smul]

variable [VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]

/-- **The principal symbol of the product-chart approximation of a chart term of `1 ⊗ Q`.** Let
`Q_ε` be the chart quantization in the product chart `e.prodEuclidean e'` and the frames
`t ⊠ τ₀`, `t ⊠ τ₁`, with cutoffs `θ ⊠ φ` and `θ' ⊠ ψ`, of the lift of `1 ⊗ b` along the second
coordinate, cut off near the axis (`TauCeti.ClassicalSymbol.conicLift`). At a covector `ζ` of
`M × N` at `p`, with components `ξ` and `η` and frequencies `ξₑ` and `ηₑ'` in the charts `e`
and `e'`,

`σ_m(Q_ε)(p, ζ) = θ(p.1) θ'(p.1) χ(‖ηₑ'‖² / (ε² (‖ξₑ‖² + ‖ηₑ'‖²))) · 1 ⊗ σ_m(Op_e'(b))(p.2, η)`,

where `θ`, `θ'` are read on `M` (`OpenPartialHomeomorph.cutoffPullback`) and `Op_e'(b)` is the
chart quantization of `b` on `N` with cutoffs `φ`, `ψ`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
    (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁]
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) (θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hΦ : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' θ φ) ⊆
      (t.externalTensor ℂ τ₁).baseSet)
    (hΨ : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' θ' ψ) ⊆
      (t.externalTensor ℂ τ₀).baseSet)
    (b : ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        hΦ hΨ
        ((b.lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((e.cutoffPullback he θ 1 p.1 * e.cutoffPullback he θ' 1 p.1 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2))) : ℝ) : ℂ) •
        sectionLiftSndCotangentSymbol E
          (sectionClassicalPrincipalSymbol m (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b))
          p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  refine ExternalTensor.linearMap_ext fun v w ↦ ?_
  rw [LinearMap.smul_apply, sectionLiftSndCotangentSymbol_tmul]
  by_cases hp : p ∈ (e.prodEuclidean e').source
  swap
  · -- Off the product chart source both sides vanish.
    rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem
      _ _ _ _ _ _ _ _ hp]
    simp only [OpenPartialHomeomorph.prodEuclidean_source, mem_prod, not_and_or] at hp
    rcases hp with hx | hy
    · simp [OpenPartialHomeomorph.cutoffPullback_apply_of_notMem he _ _ hx]
    · simp [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem
        he' _ _ _ _ _ _ _ hy]
  have hx : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  -- Read both principal symbols in the charts; the frequency in the product chart has the
  -- frequencies of `ξ` and `η` as its blocks.
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _ _
      hp,
    OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization he' _ _ _ _ _ _ _
      hx.2,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hx.1,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hx.1,
    ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_lTensor,
    EuclideanSpace.norm_sq_eq_add_norm_sq_finAddEquivProd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.sndL_apply,
    EuclideanSpace.snd_finAddLinearIsometryEquivProd,
    finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean
      (IsManifold.maximalAtlas_subset_of_le (by simp) he)
      (IsManifold.maximalAtlas_subset_of_le (by simp) he') hp ζ,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply, OpenPartialHomeomorph.prodEuclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  by_cases h0 : φ (e' p.2) * ψ (e' p.2) * (θ (e p.1) * θ' (e p.1)) = 0
  · rw [show θ (e p.1) * φ (e' p.2) * (θ' (e p.1) * ψ (e' p.2)) = 0 by linear_combination h0]
    rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  -- Where the cutoffs do not vanish, `p` lies over the base sets of the frames.
  have hx₀ : p.1 ∈ t.baseSet := by
    have := OpenPartialHomeomorph.mem_of_prodEuclideanCutoff_ne_zero hΦ hp
      (mul_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h0))
        (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
    rw [Trivialization.baseSet_externalTensor] at this
    exact this.1
  have hy₁ : p.2 ∈ τ₁.baseSet :=
    hφ ⟨e' p.2, subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul h0)),
      e'.left_inv hx.2⟩
  rw [externalTensor_symm_smul_mapL_id_left_continuousLinearMapAt_tmul t τ₀ τ₁ hx₀
      (hψ ⟨e' p.2, subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h0)),
        e'.left_inv hx.2⟩) hy₁,
    ExternalTensor.tmul_smul, ExternalTensor.tmul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **Away from the axis, the approximation of a chart term of `1 ⊗ Q` has the uncut principal
symbol.** At a point `p = (x, y)` of the source of the product chart, on the cone
`ε² (‖ξₑ‖² + ‖ηₑ'‖²) ≤ 2 ‖ηₑ'‖²` of covectors `ζ` whose component `η` on `N` is nonzero, the
principal symbol of `Q_ε` is `θ(e x) θ'(e x) 1 ⊗ σ_m(Op_e'(b))(y, η)`. For `ε ^ 2 ≤ 1` this cone
contains the covectors with `‖ξₑ‖ ≤ ‖ηₑ'‖`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_of_le
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
    (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁]
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ : e.symm '' tsupport θ ⊆ t.baseSet) (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet)
    (b : ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hη : prodCotangentSnd p ζ ≠ 0)
    (hle : ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2) ≤
      2 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ)
        ((b.lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e p.1) * θ' (e p.1) : ℝ) : ℂ) • sectionLiftSndCotangentSymbol E
        (sectionClassicalPrincipalSymbol m (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b)) p
          ζ := by
  have hp' : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  have hη' := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he') hp'.2 hη)
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    he he' t τ₀ τ₁ hφ hψ θ θ'
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ) b χ f hε hR p ζ,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hp'.1,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hp'.1,
    χ.apply_eq_one_of_one_div_two_le, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Near the axis, the approximation of a chart term of `1 ⊗ Q` has principal symbol `0`.** On
the cone `4 ‖ηₑ'‖² ≤ ε² (‖ξₑ‖² + ‖ηₑ'‖²)` around the covectors with `η = 0`, the principal symbol
of `Q_ε` vanishes. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_eq_zero
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
    (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁]
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ : e.symm '' tsupport θ ⊆ t.baseSet) (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet)
    (b : ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ}
    (hle : 4 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2 ≤
      ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2)) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ)
        ((b.lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ = 0 := by
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    he he' t τ₀ τ₁ hφ hψ θ θ'
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ) b χ f hε hR p ζ,
    χ.apply_eq_zero_of_le_one_div_four
      (div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)), mul_zero,
    Complex.ofReal_zero, zero_smul]

/-- **The principal symbol of the sum of the product-chart approximations of `1 ⊗ Q`.** Let
`∑ⱼ Op_{e'ⱼ}(bⱼ)` be a finite sum of chart quantizations on `N` whose principal symbols are real
multiples `ρⱼ(y) s(y, η)` of one function `s` on the cotangent bundle of `N`, and let `θᵢ`, `θ'ᵢ`
be cutoffs in charts `eᵢ` of `M`. Then the sum over `i` and `j` of the product-chart
approximations `Q_{ε,ij}` of the chart terms `θᵢ ⊗ Op_{e'ⱼ}(bⱼ)` has principal symbol

`σ_m(∑ᵢ ∑ⱼ Q_{ε,ij})(p, ζ) = c(p, ζ) · 1 ⊗ s(p.2, η)`,
`c = ∑ᵢ ∑ⱼ θᵢ(p.1) θ'ᵢ(p.1) ρⱼ(p.2) χ(‖ηₑ'ⱼ‖² / (ε² (‖ξₑᵢ‖² + ‖ηₑ'ⱼ‖²)))`,

a real multiple of the lift of `s` (`TauCeti.sectionLiftSndCotangentSymbol`). For `ρⱼ ≥ 0` and
`θᵢ θ'ᵢ ≥ 0` the scalar `c` is nonnegative. -/
theorem sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (τ₀ : κ → Trivialization G₀ (π G₀ F₀)) [∀ j, MemTrivializationAtlas (τ₀ j)]
    (τ₁ : κ → Trivialization G₁ (π G₁ F₁)) [∀ j, MemTrivializationAtlas (τ₁ j)]
    {φ ψ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hφ : ∀ j, (e' j).symm '' tsupport (φ j) ⊆ (τ₁ j).baseSet)
    (hψ : ∀ j, (e' j).symm '' tsupport (ψ j) ⊆ (τ₀ j).baseSet)
    {θ θ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hθ : ∀ i, (e i).symm '' tsupport (θ i) ⊆ (t i).baseSet)
    (hθ' : ∀ i, (e i).symm '' tsupport (θ' i) ⊆ (t i).baseSet)
    (b : κ → ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {s : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {ρ : κ → N → ℝ}
    (hs : ∀ j y η, sectionClassicalPrincipalSymbol m ((e' j).sectionChartQuantization (he' j)
      (τ₀ j) (τ₁ j) (φ j) (ψ j) (hφ j) (hψ j) (b j)) y η = (ρ j y : ℂ) • s y η)
    (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m (∑ i, ∑ j,
      ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t i).externalTensor ℂ (τ₀ j)) ((t i).externalTensor ℂ (τ₁ j))
        ((e i).prodEuclideanCutoff (e' j) (θ i) (φ j))
        ((e i).prodEuclideanCutoff (e' j) (θ' i) (ψ j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ i) (hφ j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ' i) (hψ j))
        (((b j).lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((∑ i, ∑ j, ρ j p.2 * ((e i).cutoffPullback (he i) (θ i) 1 p.1 *
          (e i).cutoffPullback (he i) (θ' i) 1 p.1 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) : ℝ) : ℂ) •
        sectionLiftSndCotangentSymbol E s p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  rw [sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  simp only [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_sum _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor (he i) (he' j)
    (t i) (τ₀ j) (τ₁ j) (hφ j) (hψ j) (θ i) (θ' i)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ i) (hφ j))
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ' i) (hψ j))]
  refine ExternalTensor.linearMap_ext fun v w ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, sectionLiftSndCotangentSymbol_tmul,
    sectionLiftSndCotangentSymbol_tmul, hs, LinearMap.smul_apply, ExternalTensor.tmul_smul,
    smul_smul]
  congr 1
  push_cast
  ring

/-- One term of
`exists_pos_sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`: if
`q₂ ≤ C ‖ηₑ'‖ ^ k` over `e'⁻¹(supp φ)` and `‖ξₑ‖ ^ k ≤ C' q₁` over `e⁻¹(supp θ)`, then for
`|ε| (1 + (S S') ^ (1 / k)) ≤ 1` the approximation of the chart term has the uncut principal symbol
on the cone `q₁ ≤ q₂`. -/
private theorem
    sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_of_weight_le
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
    (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁]
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ : e.symm '' tsupport θ ⊆ t.baseSet) (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet)
    (b : ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {k S S' C C' : ℝ} (hk : 0 < k) (hC0 : 0 ≤ C) (hC'0 : 0 ≤ C') (hCS : C ≤ S) (hC'S' : C' ≤ S')
    {q₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → ℝ}
    (hC : ∀ y ∈ e'.symm '' tsupport φ, ∀ η : TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ,
      q₂ y η ≤ C * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
        (η.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' y).inverse)‖ ^ k)
    (hC' : ∀ x ∈ e.symm '' tsupport θ, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ,
      ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)‖ ^ k ≤ C' * q₁ x ξ)
    (hεD : |ε| ≤ (1 + (S * S') ^ k⁻¹)⁻¹) {p : M × N}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ}
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ)
        ((b.lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((e.cutoffPullback he θ 1 p.1 * e.cutoffPullback he θ' 1 p.1 : ℝ) : ℂ) •
        sectionLiftSndCotangentSymbol E
          (sectionClassicalPrincipalSymbol m (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b))
          p ζ := by
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor he he' t τ₀ τ₁
    hφ hψ θ θ' (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ)]
  -- Either the lifted principal symbol vanishes, or the conic cutoff is `1`.
  set c := e.cutoffPullback he θ 1 p.1 * e.cutoffPullback he θ' 1 p.1
  by_cases hc : c = 0
  · simp [hc]
  by_cases h0 : p.2 ∉ e'.symm '' tsupport φ ∨ prodCotangentSnd p ζ = 0
  · rw [show sectionLiftSndCotangentSymbol E (sectionClassicalPrincipalSymbol m
        (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b)) p ζ = 0 by
      rw [sectionLiftSndCotangentSymbol_def]
      rcases h0 with hy | hη
      · rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem_symm_image he' τ₀ τ₁
          φ ψ hφ hψ b hy, LinearMap.lTensor_zero]
        -- The two zero maps differ only in writing the fibres as `ExternalTensor ℂ E F p` or
        -- `E p.1 ⊗[ℂ] F p.2`, which `rfl` unfolds.
        rfl
      · rw [hη, sectionClassicalPrincipalSymbol_zero_covector, LinearMap.lTensor_zero]
        rfl, smul_zero, smul_zero]
  obtain ⟨hy, hη⟩ := not_or.1 h0
  rw [not_not] at hy
  -- Over the supports of the cutoffs, `‖ξₑ‖ ^ k ≤ C' q₁ ≤ C' q₂ ≤ C' C ‖ηₑ'‖ ^ k`, so the conic
  -- cutoff is `1`.
  have hx : p.1 ∈ e.symm '' tsupport θ :=
    OpenPartialHomeomorph.tsupport_cutoffPullback_subset he θ 1
      (subset_tsupport _ (left_ne_zero_of_mul hc))
  have hη' := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he')
    (e'.symm_image_tsupport_subset_source φ hy) hη)
  rw [add_comm (‖_‖ ^ 2), conicCutoff_apply_div_eq_one_of_le_mul χ hk hC0 hC'0 hCS hC'S' hη'
    (norm_nonneg _) (hC' p.1 hx _) hle (hC p.2 hy _) hε hεD, mul_one]

/-- **For small `ε`, the sum of the approximations of the chart terms of `1 ⊗ Q` has the uncut
principal symbol on the cone `q₁ ≤ q₂`.** This is the counterpart of
`exists_pos_sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`
for a finite sum `∑ⱼ Op_{e'ⱼ}(bⱼ)` of chart quantizations on `N` and cutoffs `θᵢ`, `θ'ᵢ` in charts
`eᵢ` of `M`, now with `q₁` positive at nonzero covectors: there is `ε₀ > 0` such that for every
conic cutoff `χ`, frequency cutoff, `0 < |ε| ≤ ε₀` and `R ≥ 1`, at every covector `ζ = (ξ, η)` of
`M × N` at `p = (x, y)` with `q₁(x, ξ) ≤ q₂(y, η)`,

`σ_m(∑ᵢ ∑ⱼ Q_{ε,ij})(p, ζ) = (∑ᵢ θᵢ(x) θ'ᵢ(x)) · 1 ⊗ σ_m(∑ⱼ Op_{e'ⱼ}(bⱼ))(y, η)`. -/
theorem
    exists_pos_sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (τ₀ : κ → Trivialization G₀ (π G₀ F₀)) [∀ j, MemTrivializationAtlas (τ₀ j)]
    (τ₁ : κ → Trivialization G₁ (π G₁ F₁)) [∀ j, MemTrivializationAtlas (τ₁ j)]
    {φ ψ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hφ : ∀ j, (e' j).symm '' tsupport (φ j) ⊆ (τ₁ j).baseSet)
    (hψ : ∀ j, (e' j).symm '' tsupport (ψ j) ⊆ (τ₀ j).baseSet)
    {θ θ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hθ : ∀ i, (e i).symm '' tsupport (θ i) ⊆ (t i).baseSet)
    (hθ' : ∀ i, (e i).symm '' tsupport (θ' i) ⊆ (t i).baseSet)
    (b : κ → ClassicalSymbol n' G₀ G₁ m) {k : ℝ} (hk : 0 < k)
    {q₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → ℝ}
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n M k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n' N k) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n')))
      {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R), |ε| ≤ ε₀ → ∀ (p : M × N)
      (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ),
      q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ) →
      haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M)
        (N := N) ∞
      sectionClassicalPrincipalSymbol m (∑ i, ∑ j,
        ((e i).prodEuclidean (e' j)).sectionChartQuantization
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
          ((t i).externalTensor ℂ (τ₀ j)) ((t i).externalTensor ℂ (τ₁ j))
          ((e i).prodEuclideanCutoff (e' j) (θ i) (φ j))
          ((e i).prodEuclideanCutoff (e' j) (θ' i) (ψ j))
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ i) (hφ j))
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ' i) (hψ j))
          (((b j).lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
            (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
              ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
        ((∑ i, (e i).cutoffPullback (he i) (θ i) 1 p.1 *
            (e i).cutoffPullback (he i) (θ' i) 1 p.1 : ℝ) : ℂ) •
          sectionLiftSndCotangentSymbol E (sectionClassicalPrincipalSymbol m
            (∑ j, (e' j).sectionChartQuantization (he' j) (τ₀ j) (τ₁ j) (φ j) (ψ j) (hφ j)
              (hψ j) (b j))) p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  -- The weights are comparable with the chart frequencies over the supports of the cutoffs.
  choose C hC0 hC using fun j ↦
    exists_pos_forall_le_mul_norm_toDual_symm_comp_inverse_mvfderiv_rpow hq₂ (he' j)
    ((e' j).isCompact_symm_image_tsupport (φ j)) ((e' j).symm_image_tsupport_subset_source (φ j))
  choose C' hC'0 hC' using fun i ↦
    exists_pos_forall_norm_toDual_symm_comp_inverse_mvfderiv_rpow_le_mul hk.ne' hq₁ hq₁pos (he i)
    ((e i).isCompact_symm_image_tsupport (θ i)) ((e i).symm_image_tsupport_subset_source (θ i))
  have hD : 0 ≤ (∑ j, C j) * ∑ i, C' i :=
    mul_nonneg (Finset.sum_nonneg fun j _ ↦ (hC0 j).le) (Finset.sum_nonneg fun i _ ↦ (hC'0 i).le)
  refine ⟨(1 + ((∑ j, C j) * ∑ i, C' i) ^ k⁻¹)⁻¹,
    inv_pos.2 (by linarith [Real.rpow_nonneg hD k⁻¹]), fun χ f ε R hε hR hεD p ζ hle ↦ ?_⟩
  have hmem (j : κ) :=
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      (he' j) (τ₀ j) (τ₁ j) (φ j) (ψ j) (hφ j) (hψ j) (b j)
  -- The right side is the double sum of the lifts of the principal symbols of the chart terms.
  have hlift : sectionLiftSndCotangentSymbol E (sectionClassicalPrincipalSymbol m
      (∑ j, (e' j).sectionChartQuantization (he' j) (τ₀ j) (τ₁ j) (φ j) (ψ j) (hφ j) (hψ j)
        (b j))) p ζ = ∑ j, sectionLiftSndCotangentSymbol E (sectionClassicalPrincipalSymbol m
          ((e' j).sectionChartQuantization (he' j) (τ₀ j) (τ₁ j) (φ j) (ψ j) (hφ j) (hψ j)
            (b j))) p ζ := by
    refine ExternalTensor.linearMap_ext fun v w ↦ ?_
    simp only [sectionLiftSndCotangentSymbol_tmul, LinearMap.sum_apply,
      sectionClassicalPrincipalSymbol_sum _ fun j _ ↦ hmem j]
    exact TensorProduct.tmul_sum _ _ _
  rw [hlift, Complex.ofReal_sum, Finset.sum_smul,
    sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        _ _ _ _ _ _ _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum, sectionClassicalPrincipalSymbol_sum _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_of_weight_le
    (he i) (he' j) (t i) (τ₀ j) (τ₁ j) (hφ j) (hψ j) (hθ i) (hθ' i) (b j) χ f hε hR hk (hC0 j).le
    (hC'0 i).le (Finset.single_le_sum (fun j _ ↦ (hC0 j).le) (Finset.mem_univ j))
    (Finset.single_le_sum (fun i _ ↦ (hC'0 i).le) (Finset.mem_univ i)) (hC j) (hC' i) hεD hle

end Snd

/-! ### At every covector, one of the two cutoff scalars is positive -/

section Positive

attribute [local instance] prodEuclideanChartedSpace

/-- Real arithmetic for comparing the conic cutoffs of the two factors. Let `a`, `b` be the
frequencies of `ξ`, `η` in one pair of charts and `a'`, `b'` in another, with `a' ≤ C a` and
`b ≤ C' b'`, not both of `a`, `b` zero. If `0 < ε ≤ 1 / (1 + C C')`, then either `a > 0` and
the cutoff ratio `a² / (ε² (a² + b²))` is at least `1 / 2`, or `b' > 0` and the ratio
`b'² / (ε² (a'² + b'²))` is. -/
private theorem pos_and_le_sq_div_or_pos_and_le_sq_div {a b a' b' ε C C' : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ha' : 0 ≤ a') (hC : 0 ≤ C) (hC' : 0 ≤ C') (hε : 0 < ε)
    (hε₀ : ε ≤ 1 / (1 + C * C')) (haa' : a' ≤ C * a) (hbb' : b ≤ C' * b')
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (0 < a ∧ 1 / 2 ≤ a ^ 2 / (ε ^ 2 * (a ^ 2 + b ^ 2))) ∨
      (0 < b' ∧ 1 / 2 ≤ b' ^ 2 / (ε ^ 2 * (a' ^ 2 + b' ^ 2))) := by
  have hCC' : 0 ≤ C * C' := mul_nonneg hC hC'
  have hε₁ : ε ≤ 1 := hε₀.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  have hεC : ε * (C * C') ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hε₀
    nlinarith
  have hab2 : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · exact add_pos_of_pos_of_nonneg (pow_pos (ha.lt_of_ne' h) 2) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (pow_pos (hb.lt_of_ne' h) 2)
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  by_cases h : 1 / 2 ≤ a ^ 2 / (ε ^ 2 * (a ^ 2 + b ^ 2))
  · refine Or.inl ⟨ha.lt_of_ne' fun h0 ↦ ?_, h⟩
    rw [h0, zero_pow two_ne_zero, zero_div] at h
    norm_num at h
  -- Otherwise `2 a² < ε² (a² + b²) ≤ a² + ε² b²`, so `a² < ε² b²`, and `a'² ≤ (ε C C')² b'² ≤ b'²`.
  rw [not_le, div_lt_iff₀ (by positivity)] at h
  have hlt : a ^ 2 < ε ^ 2 * b ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hε2 (sq_nonneg a)]
  have hb'pos : 0 < b' := by
    have hb0 : 0 < b := by
      by_contra! hb0
      rw [le_antisymm hb0 hb] at hlt
      nlinarith [sq_nonneg a]
    by_contra! hb'0
    linarith [mul_nonpos_of_nonneg_of_nonpos hC' hb'0]
  have ha'b' : a' ^ 2 ≤ b' ^ 2 := by
    have h1 : a' ^ 2 ≤ C ^ 2 * a ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ ha' haa' 2
    have h2 : b ^ 2 ≤ C' ^ 2 * b' ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hb hbb' 2
    have h3 : (ε * (C * C')) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hεC
    calc a' ^ 2 ≤ C ^ 2 * a ^ 2 := h1
      _ ≤ C ^ 2 * (ε ^ 2 * b ^ 2) := by gcongr
      _ ≤ C ^ 2 * (ε ^ 2 * (C' ^ 2 * b' ^ 2)) := by gcongr
      _ = (ε * (C * C')) ^ 2 * b' ^ 2 := by ring
      _ ≤ 1 * b' ^ 2 := by gcongr
      _ = b' ^ 2 := one_mul _
  refine Or.inr ⟨hb'pos, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hε2 (add_nonneg (sq_nonneg a') (sq_nonneg b'))]

/-- A double sum of nonnegative reals with a positive term is positive. -/
private theorem sum_sum_pos {ι κ : Type*} [Fintype ι] [Fintype κ] {g : ι → κ → ℝ}
    (hg : ∀ i j, 0 ≤ g i j) {i₀ : ι} {j₀ : κ} (h₀ : 0 < g i₀ j₀) : 0 < ∑ i, ∑ j, g i j :=
  Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hg i j)
    ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ hg i₀ j) ⟨j₀, Finset.mem_univ _, h₀⟩⟩

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) 1 M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') 1 N]

/-- **One of the cutoff scalars of the product-chart approximations is positive.** The principal
symbols of the summed product-chart approximations of `P ⊗ 1` and `1 ⊗ Q` are `c₁ · s₁ ⊗ 1` and
`c₂ · 1 ⊗ s₂`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`),
with real scalars

`c₁ = ∑ᵢ ∑ⱼ ρᵢ(x) wⱼ(y) χ(‖ξₑᵢ‖² / (ε² (‖ξₑᵢ‖² + ‖ηₑ'ⱼ‖²)))`,
`c₂ = ∑ᵢ ∑ⱼ vᵢ(x) σⱼ(y) χ(‖ηfⱼ‖² / (ε² (‖ξdᵢ‖² + ‖ηfⱼ‖²)))`

at a covector `ζ` of `M × N` at `(x, y)` with components `ξ` and `η`, read with frequencies in
`C¹` charts `eᵢ`, `dᵢ` of `M` and `e'ⱼ`, `fⱼ` of `N`. Suppose that each of the four families of
weights `ρᵢ`, `wⱼ`, `vᵢ`, `σⱼ` is nonnegative, has compact support in the source of its chart, and
has a positive member at every point. Then there is `ε₀ > 0` such that for `0 < ε ≤ ε₀`, every conic
cutoff `χ` and every nonzero covector `ζ`, either `ξ ≠ 0` and `c₁ > 0`, or `η ≠ 0` and `c₂ > 0`.

Where `c₁ > 0`, the factor `s₁(x, ξ)` is invertible for elliptic `P`, and likewise for `c₂`; with
`c₁, c₂ ≥ 0` this is the hypothesis under which a block of `c₁ σ_P` and `c₂ σ_Q` is positive
relative to the uncut block
(`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left`, `_of_right`).
The constant `ε₀` is uniform in the point, the covector and the conic cutoff. -/
theorem exists_pos_forall_sum_sum_conicCutoff_pos_or_sum_sum_conicCutoff_pos
    {ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    {e : ι₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ₁ → OpenPartialHomeomorph N (CoordinateSpace n')}
    {d : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {f : κ₂ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') 1 N)
    (hd : ∀ i, d i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    (hf : ∀ j, f j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') 1 N)
    {ρ : ι₁ → M → ℝ} {w : κ₁ → N → ℝ} {v : ι₂ → M → ℝ} {σ : κ₂ → N → ℝ}
    (hρ : ∀ i x, 0 ≤ ρ i x) (hw : ∀ j y, 0 ≤ w j y) (hv : ∀ i x, 0 ≤ v i x)
    (hσ : ∀ j y, 0 ≤ σ j y)
    (hρc : ∀ i, HasCompactSupport (ρ i)) (hwc : ∀ j, HasCompactSupport (w j))
    (hvc : ∀ i, HasCompactSupport (v i)) (hσc : ∀ j, HasCompactSupport (σ j))
    (hρe : ∀ i, tsupport (ρ i) ⊆ (e i).source) (hwe : ∀ j, tsupport (w j) ⊆ (e' j).source)
    (hvd : ∀ i, tsupport (v i) ⊆ (d i).source) (hσf : ∀ j, tsupport (σ j) ⊆ (f j).source)
    (hρpos : ∀ x, ∃ i, 0 < ρ i x) (hwpos : ∀ y, ∃ j, 0 < w j y) (hvpos : ∀ x, ∃ i, 0 < v i x)
    (hσpos : ∀ y, ∃ j, 0 < σ j y) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (χ : ConicCutoff) (p : M × N)
      (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ), ζ ≠ 0 →
      (prodCotangentFst p ζ ≠ 0 ∧ 0 < ∑ i, ∑ j, ρ i p.1 * (w j p.2 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2))))) ∨
      (prodCotangentSnd p ζ ≠ 0 ∧ 0 < ∑ i, ∑ j, σ j p.2 * (v i p.1 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') (f j) p.2).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) (d i) p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') (f j) p.2).inverse)‖ ^ 2))))) := by
  -- Frequencies in the charts `dᵢ` are bounded by those in the `eᵢ` on the supports, and
  -- frequencies in the `e'ⱼ` by those in the `fⱼ`.
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul_of_finite
    he hd hρc hvc hρe hvd
  obtain ⟨C', hC'0, hC'⟩ := exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_le_mul_of_finite
    hf he' hσc hwc hσf hwe
  refine ⟨1 / (1 + C * C'), by have := mul_nonneg hC0 hC'0; positivity,
    fun ε hε hε₀ χ p ζ hζ ↦ ?_⟩
  -- Reference terms of `c₁` and `c₂` with positive weights at `p`.
  obtain ⟨i₁, hi₁⟩ := hρpos p.1
  obtain ⟨j₁, hj₁⟩ := hwpos p.2
  obtain ⟨i₂, hi₂⟩ := hvpos p.1
  obtain ⟨j₂, hj₂⟩ := hσpos p.2
  have hx₁ : p.1 ∈ tsupport (ρ i₁) := subset_tsupport _ hi₁.ne'
  have hy₁ : p.2 ∈ tsupport (w j₁) := subset_tsupport _ hj₁.ne'
  have hx₂ : p.1 ∈ tsupport (v i₂) := subset_tsupport _ hi₂.ne'
  have hy₂ : p.2 ∈ tsupport (σ j₂) := subset_tsupport _ hj₂.ne'
  have hab : ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i₁) p.1).inverse)‖ ≠ 0 ∨
      ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
        ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j₁) p.2).inverse)‖ ≠
        0 := by
    -- Otherwise both components of `ζ` vanish.
    by_contra! h
    refine hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 ⟨?_, ?_⟩)
    · by_contra hξ
      exact (norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero (he i₁) (hρe i₁ hx₁)
        hξ)).ne' h.1
    · by_contra hη
      exact (norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero (he' j₁) (hwe j₁ hy₁)
        hη)).ne' h.2
  rcases pos_and_le_sq_div_or_pos_and_le_sq_div (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hC0 hC'0 hε hε₀ (hC i₁ i₂ p.1 ⟨hx₁, hx₂⟩ _) (hC' j₂ j₁ p.2 ⟨hy₂, hy₁⟩ _)
      hab with ⟨ha, hχ⟩ | ⟨hb, hχ⟩
  · -- The term `(i₁, j₁)` of `c₁` is positive, and the others are nonnegative.
    refine Or.inl ⟨fun hξ ↦ by simp [hξ] at ha, sum_sum_pos (i₀ := i₁) (j₀ := j₁)
      (fun i j ↦ mul_nonneg (hρ i _) (mul_nonneg (hw j _) (χ.nonneg _))) ?_⟩
    rw [χ.apply_eq_one_of_one_div_two_le hχ, mul_one]
    exact mul_pos hi₁ hj₁
  · -- The term `(i₂, j₂)` of `c₂` is positive, and the others are nonnegative.
    refine Or.inr ⟨fun hη ↦ by simp [hη] at hb, sum_sum_pos (i₀ := i₂) (j₀ := j₂)
      (fun i j ↦ mul_nonneg (hσ j _) (mul_nonneg (hv i _) (χ.nonneg _))) ?_⟩
    rw [χ.apply_eq_one_of_one_div_two_le hχ, mul_one]
    exact mul_pos hj₂ hi₂

end Positive

/-! ### The two cut-off scalars do not vanish together -/

section CutoffScalars

attribute [local instance] prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) 1 M] [IsManifold 𝓘(ℝ, CoordinateSpace n') 1 N]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}

/-- **The cut-off scalars of `P ⊗ 1` and `1 ⊗ Q` add up to at least the weights.** Let `w i j ≥ 0`
be weights on pairs of charts `eᵢ` of `M` and `e'ⱼ` of `N`, nonzero only when `p = (x, y)` lies in
both chart sources, and let `ξᵢ` and `ηⱼ` be the frequencies in `eᵢ` and `e'ⱼ` of the components
on `M` and `N` of a nonzero covector `ζ` at `p`. For `0 < |ε| ≤ 1` and every conic cutoff `χ`,
`∑ᵢ ∑ⱼ wᵢⱼ ≤ c₁ + c₂`, with `c₁ = ∑ᵢ ∑ⱼ wᵢⱼ χ(‖ξᵢ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²)))` and
`c₂ = ∑ᵢ ∑ⱼ wᵢⱼ χ(‖ηⱼ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²)))`. With `wᵢⱼ = ρᵢ(x) ρ'ⱼ(y)` for the weights of chart
decompositions of `P` and `Q`, when the products `θ θ'` of the localizing cutoffs are `ρ'ⱼ` on `N`
and `ρᵢ` on `M`, these are the scalars of the sums of the product-chart approximations of `P ⊗ 1`
and `1 ⊗ Q`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`).
For partitions of unity the weights add up to `1`, so `c₁ + c₂ ≥ 1`. -/
theorem sum_sum_le_sum_sum_mul_conicCutoff_add_sum_sum_mul_conicCutoff
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') 1 N)
    (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0) (hε1 : |ε| ≤ 1) {p : M × N} {w : ι → κ → ℝ}
    (hw : ∀ i j, 0 ≤ w i j)
    (hwe : ∀ i j, w i j ≠ 0 → p.1 ∈ (e i).source ∧ p.2 ∈ (e' j).source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    ∑ i, ∑ j, w i j ≤ ∑ i, ∑ j, w i j *
      χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 /
        (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
          ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2))) +
      ∑ i, ∑ j, w i j *
      χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2 /
        (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
          ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2))) := by
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rcases (hw i j).eq_or_lt with h | h
  · simp [← h]
  obtain ⟨hx, hy⟩ := hwe i j h.ne'
  -- Both components of `ζ` vanish only if `ζ` does, so one of the two frequencies is nonzero.
  have hpos : 0 < ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
      ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
        ((prodCotangentSnd p ζ).comp
          (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2 := by
    by_cases hξ : prodCotangentFst p ζ = 0
    · have hη : prodCotangentSnd p ζ ≠ 0 := fun hη ↦
        hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 ⟨hξ, hη⟩)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (pow_pos (norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero (he' j) hy hη)) 2)
    · exact add_pos_of_pos_of_nonneg
        (pow_pos (norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero (he i) hx hξ)) 2)
        (sq_nonneg _)
  exact le_mul_of_one_le_right h.le
    (χ.one_le_apply_div_add_apply_div hpos.ne' hε hε1)

/-- **One of the two cut-off scalars is positive, on a nonzero component.** Let `uᵢⱼ`, `vᵢⱼ ≥ 0`
be weights on pairs of charts `eᵢ` of `M` and `e'ⱼ` of `N`, and `ξᵢ`, `ηⱼ` the frequencies in
`eᵢ`, `e'ⱼ` of the components `ξ`, `η` of a nonzero covector `ζ` at `p`. If `0 < |ε| ≤ 1` and some
pair of charts around `p` carries positive weights `uᵢⱼ` and `vᵢⱼ`, then either `ξ ≠ 0` and
`c₁ = ∑ᵢ ∑ⱼ uᵢⱼ χ(‖ξᵢ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²))) > 0`, or `η ≠ 0` and
`c₂ = ∑ᵢ ∑ⱼ vᵢⱼ χ(‖ηⱼ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²))) > 0`. These are the scalars of the sums of the
product-chart approximations of `P ⊗ 1` and `1 ⊗ Q`, with `uᵢⱼ = ρᵢ(p.1) θⱼ(p.2) θ'ⱼ(p.2)` and
`vᵢⱼ = θᵢ(p.1) θ'ᵢ(p.1) ρⱼ(p.2)`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`). -/
theorem prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') 1 N)
    (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1) {u v : ι → κ → ℝ}
    (hu : ∀ i j, 0 ≤ u i j) (hv : ∀ i j, 0 ≤ v i j) {p : M × N}
    (hp : ∃ i j, 0 < u i j ∧ 0 < v i j ∧ p.1 ∈ (e i).source ∧ p.2 ∈ (e' j).source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    (prodCotangentFst p ζ ≠ 0 ∧ 0 < ∑ i, ∑ j, u i j *
      χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 /
        (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
          ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) ∨
    (prodCotangentSnd p ζ ≠ 0 ∧ 0 < ∑ i, ∑ j, v i j *
      χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2 /
        (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
          ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) := by
  obtain ⟨i, j, hui, hvj, hx, hy⟩ := hp
  set ξ' := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)
  set η' := (InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
    ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)
  have hone {r d : ℝ} (h : 1 / 2 ≤ r / d) : χ (r / (ε ^ 2 * d)) = 1 :=
    mul_comm d (ε ^ 2) ▸ χ.apply_div_mul_sq_eq_one hε hε₁ h
  -- In the charts `eᵢ` and `e'ⱼ`, the frequency `(ξ', η')` of `ζ` is nonzero.
  have hne : (ξ', η') ≠ 0 := fun h ↦ by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h
    exact hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1
      ⟨of_not_not fun hξ ↦ toDual_symm_comp_inverse_mvfderiv_ne_zero (he i) hx hξ h₁,
        of_not_not fun hη ↦ toDual_symm_comp_inverse_mvfderiv_ne_zero (he' j) hy hη h₂⟩)
  rcases ne_zero_and_one_half_le_norm_fst_sq_div_or hne with ⟨h0, h⟩ | ⟨h0, h⟩
  · refine .inl ⟨fun hξ ↦ h0 (by simp [ξ', hξ]), ?_⟩
    exact sum_sum_pos (i₀ := i) (j₀ := j) (fun i j ↦ mul_nonneg (hu i j) (χ.nonneg _))
      (mul_pos hui ((hone h).symm ▸ one_pos))
  · refine .inr ⟨fun hη ↦ h0 (by simp [η', hη]), ?_⟩
    exact sum_sum_pos (i₀ := i) (j₀ := j) (fun i j ↦ mul_nonneg (hv i j) (χ.nonneg _))
      (mul_pos hvj ((hone h).symm ▸ one_pos))

/-- **One of the two cut-off scalars is positive, on a nonzero component, for common weights.**
The case `u = v = w` of
`TauCeti.prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos`
for weights `wᵢⱼ` of positive sum, nonzero only on pairs of charts around `p`. The rescaled external
product block of `c₁ σ_P` and `c₂ σ_Q` is then positive relative to the uncut block
(`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left`). -/
theorem pos_and_prodCotangentFst_ne_zero_or_pos_and_prodCotangentSnd_ne_zero
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') 1 N)
    (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0) (hε1 : |ε| ≤ 1) {p : M × N} {w : ι → κ → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hw0 : 0 < ∑ i, ∑ j, w i j)
    (hwe : ∀ i j, w i j ≠ 0 → p.1 ∈ (e i).source ∧ p.2 ∈ (e' j).source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    (0 < ∑ i, ∑ j, w i j *
      χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 /
        (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
          ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2))) ∧
      prodCotangentFst p ζ ≠ 0) ∨
    (0 < ∑ i, ∑ j, w i j *
      χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2 /
        (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
          ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
            ((prodCotangentSnd p ζ).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2))) ∧
      prodCotangentSnd p ζ ≠ 0) := by
  obtain ⟨i, j, h⟩ : ∃ i j, 0 < w i j := by
    by_contra! h
    exact hw0.not_ge (Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ h i j)
  exact (prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos he
    he' χ hε hε1 hw hw ⟨i, j, h, h, hwe i j h.ne'⟩ hζ).imp And.symm And.symm

end CutoffScalars

end TauCeti
