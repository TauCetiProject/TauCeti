/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Prod
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Prod
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.ConicLift
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Tensor
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Prod

/-!
# The principal symbols of the product-chart approximations of `P ⊗ 1` and `1 ⊗ Q`

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts `c = e.prodEuclidean e'` (`TauCeti.prodEuclideanChartedSpace`). A chart term
`Op_e(a)` of an operator `P : Γ(E₀) → Γ(E₁)` on `M`, localized on `N` by a cutoff `θ`, is compared
in `TauCeti.exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le` with
the classical operator `Q_ε : Γ(E₀ ⊠ F) → Γ(E₁ ⊠ F)` on `M × N`: the chart quantization in `c`,
with cutoffs `φ ⊠ θ` and `ψ ⊠ θ'` and the product frames, of the lift `(a ⊗ 1)_ε` of `a ⊗ 1` along
the first block `P₁` of the coordinates, cut off near the axis `P₁ ζ = 0`
(`TauCeti.ClassicalSymbol.conicLift`). This file computes the principal symbol of `Q_ε`.

At a point `p = (x, y)` and a covector `ζ` of `M × N`, with components `ξ` on `M` and `η` on `N`
(`TauCeti.prodCotangentFst`, `TauCeti.prodCotangentSnd`) whose frequencies in the charts `e` and
`e'` are `η₁` and `η₂`,

`σ(Q_ε)(p, ζ) = θ(e' y) θ'(e' y) χ(‖η₁‖² / (ε² (‖η₁‖² + ‖η₂‖²))) · σ(Op_e(a))(x, ξ) ⊗ 1`

(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor`), the cutoffs
`θ`, `θ'` read on `N` (`OpenPartialHomeomorph.cutoffPullback`), so the formula holds at every
point. So the principal symbol of the approximation is that of the chart term of `P`, tensored with
the identity of `F` (`TauCeti.sectionLiftFstCotangentSymbol`) and multiplied by a scalar in
`[0, 1]` when the cutoffs take values in `[0, 1]`. The scalar is the angular cutoff of the
frequency `(η₁, η₂)` of `ζ` in `c`, which by
`TauCeti.finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean` has the blocks `η₁` and
`η₂`. In the same way the approximation of a chart term `Op_{e'}(b)` of `Q : Γ(F₀) → Γ(F₁)` on `N`,
the lift of `1 ⊗ b` along the second block `P₂` cut off near the axis `P₂ ζ = 0`, has principal
symbol

`θ(e x) θ'(e x) χ(‖η₂‖² / (ε² (‖η₁‖² + ‖η₂‖²))) · 1 ⊗ σ(Op_{e'}(b))(y, η)`

(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor`).

If the chart terms `Op_{eᵢ}(aᵢ)` of `P` have principal symbols `gᵢ(x) σ(P)(x, ξ)` with `gᵢ ≥ 0`, as
when `P` is cut into chart terms by a partition of unity, then summing these formulas over the
chart terms and over cutoffs `θⱼ` on `N` with values in `[0, 1]` writes the principal symbol of the
classical approximation of `P ⊗ 1` as a nonnegative scalar multiple `c₁(p, ζ)` of
`σ(P)(x, ξ) ⊗ 1`, and likewise for `1 ⊗ Q`. This is the form in which cut-off product blocks are
positive relative to the uncut block
(`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left`).

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor`: the
  principal symbol of the product-chart approximation of a chart term of `P ⊗ 1`.
* `TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor`: the
  principal symbol of the product-chart approximation of a chart term of `1 ⊗ Q`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (principal
  symbols of pseudodifferential operators between bundles).
-/

public section

noncomputable section

open Bundle Set Function TauCeti WithLp
open scoped ContDiff Manifold TensorProduct Distributions

namespace TauCeti

section Fst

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
  [∀ y, Module ℂ (F y)] [∀ y, TopologicalSpace (F y)]
  [FiberBundle G F] [VectorBundle ℂ G F]
  {m : ℝ}

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
  (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
  (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
  (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ]

/-- **The principal symbol of the product-chart approximation of a chart term of `P ⊗ 1`.** Let
`Op_e(a)` be the chart quantization on `M` of a classical symbol `a` of order `m`, in the frames
`t₀`, `t₁` and localized by `φ`, `ψ`, and let `Q_ε` be the chart quantization in the product chart
`c = e.prodEuclidean e'` and the product frames `t₀ ⊠ τ`, `t₁ ⊠ τ`, localized by `φ ⊠ θ` and
`ψ ⊠ θ'`, of the lift of `a ⊗ 1` along the first block `P₁` of the coordinates, cut off near the
axis `P₁ ζ = 0` (`TauCeti.ClassicalSymbol.conicLift`). At `p = (x, y)` and a covector `ζ` with
components `ξ`, `η` whose frequencies in `e` and `e'` are `η₁` and `η₂`,

`σ(Q_ε)(p, ζ) = θ(e' y) θ'(e' y) χ(‖η₁‖² / (ε² (‖η₁‖² + ‖η₂‖²))) · σ(Op_e(a))(x, ξ) ⊗ 1`,

with `θ`, `θ'` read on `N` through `e'` (and `0` off its source). -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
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
        hΦ hΨ ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((e'.cutoffPullback he' θ 1 p.2 * e'.cutoffPullback he' θ' 1 p.2 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
                ((prodCotangentFst p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2))) : ℝ) : ℂ) •
        sectionLiftFstCotangentSymbol F
          (sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a))
          p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  obtain hp | hp := em' (p ∈ (e.prodEuclidean e').source)
  · rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem _
      _ _ _ _ _ _ _ hp]
    rcases not_and_or.1 (by simpa using hp) with h | h
    · refine ExternalTensor.linearMap_ext fun u w ↦ ?_
      rw [LinearMap.smul_apply, sectionLiftFstCotangentSymbol_tmul,
        OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem _
          _ _ _ _ _ _ _ h, LinearMap.zero_apply, LinearMap.zero_apply, ExternalTensor.zero_tmul,
        smul_zero]
    · rw [OpenPartialHomeomorph.cutoffPullback_apply_of_notMem _ _ _ h, zero_mul, zero_mul,
        Complex.ofReal_zero, zero_smul]
  obtain ⟨hx, hy⟩ : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  -- The frequency `η` of `ζ` in the product chart has the blocks `η₁` and `η₂`.
  have hF := finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean
    (IsManifold.maximalAtlas_subset_of_le (by simp) he)
    (IsManifold.maximalAtlas_subset_of_le (by simp) he') hp ζ
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _
      _ hp, LinearMap.smul_apply, sectionLiftFstCotangentSymbol_tmul,
    OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization he _ _ _ _ _ _
      _ hx, e'.cutoffPullback_one_apply_of_mem he' _ hy,
    e'.cutoffPullback_one_apply_of_mem he' _ hy]
  simp only [ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_rTensor, OpenPartialHomeomorph.prodEuclideanCutoff_apply,
    OpenPartialHomeomorph.prodEuclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, fstL_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    EuclideanSpace.fst_finAddLinearIsometryEquivProd,
    EuclideanSpace.norm_sq_eq_finAddEquivProd, hF]
  -- Both sides are multiples of `φ(e x) θ(e' y) ψ(e x) θ'(e' y)`, which vanishes unless `p` lies
  -- over the base sets of the frames.
  rw [ExternalTensor.smul_tmul', smul_smul]
  rcases eq_or_ne (φ (e p.1) * θ (e' p.2) * (ψ (e p.1) * θ' (e' p.2))) 0 with h0 | h0
  · simp only [mul_eq_zero] at h0
    rcases h0 with (h | h) | h | h <;> simp [h]
  -- Otherwise `(e.prodEuclidean e') p` lies in the supports of both product cutoffs.
  have hΦp : p ∈ t₁.baseSet ×ˢ τ.baseSet := by
    simpa [hx, hy] using
      hΦ ⟨e.prodEuclidean e' p, subset_tsupport _ (by simpa using left_ne_zero_of_mul h0), rfl⟩
  have hΨp : p ∈ t₀.baseSet ×ˢ τ.baseSet := by
    simpa [hx, hy] using
      hΨ ⟨e.prodEuclidean e' p, subset_tsupport _ (by simpa using right_ne_zero_of_mul h0), rfl⟩
  have hΦp' : p ∈ (t₁.externalTensor ℂ τ).baseSet := by rwa [Trivialization.baseSet_externalTensor]
  rw [Trivialization.continuousLinearMapAt_externalTensor_tmul hΨp, smul_apply,
    ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply, ← Complex.coe_smul,
    ← Trivialization.symmL_apply (R := ℂ) _ hΦp', map_smul,
    Trivialization.symmL_apply (R := ℂ) _ hΦp', Trivialization.externalTensor_symm_apply_tmul hΦp,
    ← τ.symmL_apply (R := ℂ) hΦp.2, τ.symmL_continuousLinearMapAt hΦp.2,
    ← ExternalTensor.smul_tmul', smul_smul]
  exact congrArg (· • _) (by push_cast; ring)

end Fst

section Snd

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle V E] [VectorBundle ℂ V E]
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

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
  (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁]

/-- **The principal symbol of the product-chart approximation of a chart term of `1 ⊗ Q`.** Let
`Op_{e'}(b)` be the chart quantization on `N` of a classical symbol `b` of order `m`, in the frames
`τ₀`, `τ₁` and localized by `φ`, `ψ`, and let `Q_ε` be the chart quantization in the product chart
`c = e.prodEuclidean e'` and the product frames `t ⊠ τ₀`, `t ⊠ τ₁`, localized by `θ ⊠ φ` and
`θ' ⊠ ψ`, of the lift of `1 ⊗ b` along the second block `P₂` of the coordinates, cut off near the
axis `P₂ ζ = 0` (`TauCeti.ClassicalSymbol.conicLift`). At `p = (x, y)` and a covector `ζ` with
components `ξ`, `η` whose frequencies in `e` and `e'` are `η₁` and `η₂`,

`σ(Q_ε)(p, ζ) = θ(e x) θ'(e x) χ(‖η₂‖² / (ε² (‖η₁‖² + ‖η₂‖²))) · 1 ⊗ σ(Op_{e'}(b))(y, η)`,

with `θ`, `θ'` read on `M` through `e` (and `0` off its source). -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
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
        hΦ hΨ ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((e.cutoffPullback he θ 1 p.1 * e.cutoffPullback he θ' 1 p.1 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
                ((prodCotangentFst p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2))) : ℝ) : ℂ) •
        sectionLiftSndCotangentSymbol E
          (sectionClassicalPrincipalSymbol m (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b))
          p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  obtain hp | hp := em' (p ∈ (e.prodEuclidean e').source)
  · rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem _
      _ _ _ _ _ _ _ hp]
    rcases not_and_or.1 (by simpa using hp) with h | h
    · rw [OpenPartialHomeomorph.cutoffPullback_apply_of_notMem _ _ _ h, zero_mul, zero_mul,
        Complex.ofReal_zero, zero_smul]
    · refine ExternalTensor.linearMap_ext fun u w ↦ ?_
      rw [LinearMap.smul_apply, sectionLiftSndCotangentSymbol_tmul,
        OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem _
          _ _ _ _ _ _ _ h, LinearMap.zero_apply, LinearMap.zero_apply, ExternalTensor.tmul_zero,
        smul_zero]
  obtain ⟨hx, hy⟩ : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  -- The frequency `η` of `ζ` in the product chart has the blocks `η₁` and `η₂`.
  have hF := finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean
    (IsManifold.maximalAtlas_subset_of_le (by simp) he)
    (IsManifold.maximalAtlas_subset_of_le (by simp) he') hp ζ
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _
      _ hp, LinearMap.smul_apply, sectionLiftSndCotangentSymbol_tmul,
    OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization he' _ _ _ _ _ _
      _ hy, e.cutoffPullback_one_apply_of_mem he _ hx, e.cutoffPullback_one_apply_of_mem he _ hx]
  simp only [ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_lTensor, OpenPartialHomeomorph.prodEuclideanCutoff_apply,
    OpenPartialHomeomorph.prodEuclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, sndL_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    EuclideanSpace.snd_finAddLinearIsometryEquivProd,
    EuclideanSpace.norm_sq_eq_finAddEquivProd, hF]
  -- Both sides are multiples of `θ(e x) φ(e' y) θ'(e x) ψ(e' y)`, which vanishes unless `p` lies
  -- over the base sets of the frames.
  rw [ExternalTensor.tmul_smul, smul_smul]
  rcases eq_or_ne (θ (e p.1) * φ (e' p.2) * (θ' (e p.1) * ψ (e' p.2))) 0 with h0 | h0
  · simp only [mul_eq_zero] at h0
    rcases h0 with (h | h) | h | h <;> simp [h]
  -- Otherwise `(e.prodEuclidean e') p` lies in the supports of both product cutoffs.
  have hΦp : p ∈ t.baseSet ×ˢ τ₁.baseSet := by
    simpa [hx, hy] using
      hΦ ⟨e.prodEuclidean e' p, subset_tsupport _ (by simpa using left_ne_zero_of_mul h0), rfl⟩
  have hΨp : p ∈ t.baseSet ×ˢ τ₀.baseSet := by
    simpa [hx, hy] using
      hΨ ⟨e.prodEuclidean e' p, subset_tsupport _ (by simpa using right_ne_zero_of_mul h0), rfl⟩
  have hΦp' : p ∈ (t.externalTensor ℂ τ₁).baseSet := by rwa [Trivialization.baseSet_externalTensor]
  rw [Trivialization.continuousLinearMapAt_externalTensor_tmul hΨp, smul_apply,
    ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply, ← Complex.coe_smul,
    ← Trivialization.symmL_apply (R := ℂ) _ hΦp', map_smul,
    Trivialization.symmL_apply (R := ℂ) _ hΦp', Trivialization.externalTensor_symm_apply_tmul hΦp,
    ← t.symmL_apply (R := ℂ) hΦp.1, t.symmL_continuousLinearMapAt hΦp.1,
    smul_smul]
  exact congrArg (· • _) (by push_cast; ring)

end Snd

end TauCeti
