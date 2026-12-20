/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DirectSum
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Prod
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint
import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.LinearMap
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
is `O(ε ^ m)` close to the chart term on pure tensors.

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
(`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left`).

**Positivity relative to the uncut block.** At a nonzero covector `ζ`, the two scalars `c₁` of
the approximations of `P ⊗ 1` and `c₂` of those of `1 ⊗ Q`, summed over the same pairs of charts
`(eᵢ, e'ⱼ)` with nonnegative weights, cannot both vanish on the relevant component: if `0 < |ε| ≤ 1`
and the weights of some pair of charts around `p` are positive, then either `ξ ≠ 0` and `c₁ > 0`,
or `η ≠ 0` and `c₂ > 0`
(`TauCeti.prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos`),
because in that pair of charts one of the two ratios in the cutoffs is at least `1 / 2`. Between
Hermitian bundles, an operator
`[[T₁₁, T₁₂], [T₂₁, T₂₂]] : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` whose entries have the
principal symbols `c₁ σ_P ⊗ 1`, `-c₂ 1 ⊗ σ_Q†`, `c₂ 1 ⊗ σ_Q` and `c₁ σ_P† ⊗ 1` at `ζ`, with
`c₁, c₂ ≥ 0` and one of them positive on a bijective factor, has principal symbol positive relative
to the uncut block `A = [[σ_P ⊗ 1, -(1 ⊗ σ_Q†)], [1 ⊗ σ_Q, σ_P† ⊗ 1]]` at `ζ`
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos`): for every `w ≠ 0`, the
orthogonal sum of the inner products of the components of `A w` and `σ_m(T) w` has positive real
part. This is the form in which an equivariant index is compared along a continuous homotopy of
symbols starting at `A`
(`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral`), for the
orthogonal sums of the external tensor products (`TauCeti.HermitianSum.inner_apply`).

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
* `TauCeti.prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos`:
  at a nonzero covector, one of the scalars of these sums is positive on a nonzero component.
* `TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos`: a block of such rescaled
  lifts is positive relative to the uncut block.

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
open scoped ContDiff Manifold TensorProduct Distributions InnerProductSpace

namespace TauCeti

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

end Snd

/-! ### Positivity relative to the uncut block -/

section Positivity

attribute [local instance] prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]

/-- **At a nonzero covector, one of the conic cutoffs of the product-chart approximations is
positive on a nonzero component.** Let `eᵢ` be charts of `M`, `e'ⱼ` charts of `N`, and `uᵢⱼ`,
`vᵢⱼ ≥ 0` weights. At a covector `ζ` of `M × N` at `p` with components `ξ` and `η` and frequencies
`ξᵢ` and `ηⱼ` in the charts `eᵢ` and `e'ⱼ`, put

`c₁ = ∑ᵢ ∑ⱼ uᵢⱼ χ(‖ξᵢ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²)))`, `c₂ = ∑ᵢ ∑ⱼ vᵢⱼ χ(‖ηⱼ‖² / (ε² (‖ξᵢ‖² + ‖ηⱼ‖²)))`,

the form of the scalars of the principal symbols of the sums of the product-chart approximations
of `P ⊗ 1` and of `1 ⊗ Q` over the same pairs of charts, with `uᵢⱼ = ρᵢ(p.1) θⱼ(p.2) θ'ⱼ(p.2)`
and `vᵢⱼ = θᵢ(p.1) θ'ᵢ(p.1) ρⱼ(p.2)`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`).
If `0 < |ε| ≤ 1` and some pair of charts whose sources contain `p.1` and `p.2` carries positive
weights `uᵢⱼ` and `vᵢⱼ`, then at every nonzero `ζ`, either `ξ ≠ 0` and `c₁ > 0`, or `η ≠ 0` and
`c₂ > 0`. -/
theorem prodCotangentFst_ne_zero_and_sum_sum_pos_or_prodCotangentSnd_ne_zero_and_sum_sum_pos
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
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
  -- The frequencies of `ζ` in the charts `eᵢ` and `e'ⱼ`.
  set ξ' := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)
  set η' := (InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
    ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)
  have hε₂ : 0 < ε ^ 2 ∧ ε ^ 2 ≤ 1 :=
    ⟨by positivity, by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hε₁⟩
  -- A cutoff whose ratio is at least `1 / 2` is still `1` after division by `ε² ≤ 1`.
  have hone {r d : ℝ} (h : 1 / 2 ≤ r / d) : χ (r / (ε ^ 2 * d)) = 1 := by
    rw [mul_comm, ← div_div]
    exact χ.apply_eq_one_of_one_div_two_le (h.trans (le_div_self (by linarith) hε₂.1 hε₂.2))
  -- One term of a double sum of nonnegative terms bounds the sum from below.
  have hterm (g : ι → κ → ℝ) (hg : ∀ i j, 0 ≤ g i j) : g i j ≤ ∑ i, ∑ j, g i j :=
    (Finset.single_le_sum (f := g i) (fun j _ ↦ hg i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, g i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hg i j) (Finset.mem_univ i))
  -- In the charts `eᵢ` and `e'ⱼ`, the frequency `(ξ', η')` of `ζ` is nonzero.
  have hne : (ξ', η') ≠ 0 := by
    intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h
    refine hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 ⟨?_, ?_⟩)
    · by_contra hξ
      exact toDual_symm_comp_inverse_mvfderiv_ne_zero
        (IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hx hξ h₁
    · by_contra hη
      exact toDual_symm_comp_inverse_mvfderiv_ne_zero
        (IsManifold.maximalAtlas_subset_of_le (by simp) (he' j)) hy hη h₂
  rcases ne_zero_and_one_half_le_norm_fst_sq_div_or hne with ⟨h0, h⟩ | ⟨h0, h⟩
  · refine .inl ⟨fun hξ ↦ h0 (by simp [ξ', hξ]), ?_⟩
    refine lt_of_lt_of_le ?_ (hterm _ fun i j ↦ mul_nonneg (hu i j) (χ.nonneg _))
    exact mul_pos hui (lt_of_lt_of_eq one_pos (hone h).symm)
  · refine .inr ⟨fun hη ↦ h0 (by simp [η', hη]), ?_⟩
    refine lt_of_lt_of_le ?_ (hterm _ fun i j ↦ mul_nonneg (hv i j) (χ.nonneg _))
    exact mul_pos hvj (lt_of_lt_of_eq one_pos (hone h).symm)

variable [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℂ V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℂ V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℂ W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℂ W₁ F₁]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N] in
/-- **A block of rescaled lifts is positive relative to the uncut block.** Let `a(x, ξ) : E₀ → E₁`
and `b(y, η) : F₀ → F₁` be families of linear maps between Hermitian bundles over `M` and `N`, such
as the principal symbols of operators `P` and `Q`, and let
`T = [[T₁₁, T₁₂], [T₂₁, T₂₂]] : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` be an operator with
classical entries of order `m` whose principal symbols at a covector `ζ` of `M × N` at `p`, with
components `ξ` and `η`, are

`c₁ a(x, ξ) ⊗ 1`, `-c₂ 1 ⊗ b(y, η)†`, `c₂ 1 ⊗ b(y, η)` and `c₁ a(x, ξ)† ⊗ 1`

for real `c₁, c₂ ≥ 0`, as for the sums of the product-chart approximations of `P ⊗ 1`, `1 ⊗ Q†`,
`1 ⊗ Q` and `P† ⊗ 1` with the same cutoff data. If `c₁ > 0` and `a(x, ξ)` is bijective, or
`c₂ > 0` and `b(y, η)` is bijective, then `σ_m(T)` is positive relative to the uncut block
`A = [[a ⊗ 1, -(1 ⊗ b†)], [1 ⊗ b, a† ⊗ 1]]` at `ζ`: for every `w ≠ 0`, the orthogonal sum of the
inner products of the components of `A w` and `σ_m(T)(p, ζ) w` has positive real part. -/
theorem re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos {m : ℝ}
    {a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {T₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
      ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀, ExternalTensor ℂ E₁ F₀⟯}
    {T₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
      ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₀, ExternalTensor ℂ E₁ F₀⟯}
    {T₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
      ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁, ExternalTensor ℂ E₀ F₁⟯}
    {T₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
      ExternalTensor ℂ E₁ F₁⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₁, ExternalTensor ℂ E₀ F₁⟯}
    (h₁₁ : T₁₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₁₂ : T₁₂ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂₁ : T₂₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂₂ : T₂₂ ∈ sectionClassicalPseudodifferentialOperators m) {p : M × N}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} {c₁ c₂ : ℝ}
    (hσ₁₁ : sectionClassicalPrincipalSymbol m T₁₁ p ζ =
      (c₁ : ℂ) • sectionLiftFstCotangentSymbol F₀ a p ζ)
    (hσ₁₂ : sectionClassicalPrincipalSymbol m T₁₂ p ζ =
      -((c₂ : ℂ) • sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ b) p ζ))
    (hσ₂₁ : sectionClassicalPrincipalSymbol m T₂₁ p ζ =
      (c₂ : ℂ) • sectionLiftSndCotangentSymbol E₀ b p ζ)
    (hσ₂₂ : sectionClassicalPrincipalSymbol m T₂₂ p ζ =
      (c₁ : ℂ) • sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ a) p ζ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc : 0 < c₁ ∧ Bijective (a p.1 (prodCotangentFst p ζ)) ∨
      0 < c₂ ∧ Bijective (b p.2 (prodCotangentSnd p ζ)))
    {w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p} (hw : w ≠ 0) :
    0 < RCLike.re
      (⟪((((sectionLiftFstCotangentSymbol F₀ a p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ b) p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ b p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ a) p ζ)) w).1 :
            E₁ p.1 ⊗[ℂ] F₀ p.2),
        (sectionClassicalPrincipalSymbol m
          (ContMDiffSection.blockLinearMap T₁₁ T₁₂ T₂₁ T₂₂) p ζ w).1⟫_ℂ +
      ⟪((((sectionLiftFstCotangentSymbol F₀ a p ζ).coprod
            (-sectionLiftSndCotangentSymbol E₁ (sectionSymbolAdjoint W₀ W₁ b) p ζ)).prod
          ((sectionLiftSndCotangentSymbol E₀ b p ζ).coprod
            (sectionLiftFstCotangentSymbol F₁ (sectionSymbolAdjoint V₀ V₁ a) p ζ)) w).2 :
            E₀ p.1 ⊗[ℂ] F₁ p.2),
        (sectionClassicalPrincipalSymbol m
          (ContMDiffSection.blockLinearMap T₁₁ T₁₂ T₂₁ T₂₂) p ζ w).2⟫_ℂ) := by
  rw [sectionClassicalPrincipalSymbol_blockLinearMap h₁₁ h₁₂ h₂₁ h₂₂, hσ₁₁, hσ₁₂, hσ₂₁, hσ₂₂]
  -- The lifts are `a ⊗ 1` and `1 ⊗ b` on the fibres `E p.1 ⊗ F p.2` of the external tensor
  -- products, where the linear block lemma applies.
  simp only [sectionLiftFstCotangentSymbol_def, sectionLiftSndCotangentSymbol_def,
    sectionSymbolAdjoint_eq]
  -- Elaborating the fibrewise lemma before comparing it with the goal, whose fibres are written as
  -- external tensor products, keeps the unification cheap.
  have h := LinearMap.re_inner_prod_coprod_rTensor_lTensor_smul_pos
    (a := a p.1 (prodCotangentFst p ζ)) (b := b p.2 (prodCotangentSnd p ζ)) hc₁ hc₂ hc
    (w := w) hw
  exact h

end Positivity

end TauCeti
