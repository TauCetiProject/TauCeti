/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.Prod
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Prod

/-!
# The principal symbols of the product-chart approximations of `P ⊗ 1` and `1 ⊗ Q`

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts `c = e.prodEuclidean e'` (`TauCeti.prodEuclideanChartedSpace`). A chart term
`Op_e(a)` of an operator `P : Γ(E₀) → Γ(E₁)` on `M`, amplified to `P ⊗ 1` on the external tensor
products `E₀ ⊠ F → E₁ ⊠ F` and localized by cutoffs `θ`, `θ'` in a chart `e'` of `N` with
`θ' = 1` on the support of `θ`, is approximated by a classical operator `Q_ε` on `M × N`: the chart
quantization in `c` of the lift of `a ⊗ 1` along the first coordinate `P₁` of `ℝⁿ⁺ⁿ' = ℝⁿ × ℝⁿ'`,
cut off near the axis `P₁ ζ = 0` (`TauCeti.ClassicalSymbol.conicLift`). The file
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart` bounds
the distance of `Q_ε` to the chart term by `C ε ^ m`. This file computes the principal symbol of
`Q_ε` (`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor`): at a
point `p = (x, y)` of the source of `c` and a covector `ζ` of `M × N` at `p`, with frequency `η`
in `c` and component `ξ` on `M` (`TauCeti.prodCotangentFst`),

`σ_m(Q_ε)(p, ζ) = θ(e' y) χ(‖P₁ η‖² / (ε² ‖η‖²)) · σ_m(Op_e(a))(x, ξ) ⊗ 1`.

So `σ_m(Q_ε)(p, ζ)` is the principal symbol of the chart term of `P` at `(x, ξ)`, tensored with the
identity of `F_y` (`TauCeti.sectionLiftFstCotangentSymbol`), times a nonnegative scalar: the conic
cutoff `χ` read on the frequency of `ζ` in the product chart, times the cutoff `θ` on `N`. The same
holds for the approximations of the chart terms `θ s ⊠ Op_{e'}(b) u` of `1 ⊗ Q`, with
`1 ⊗ σ_m(Op_{e'}(b))(y, ξ')` and the second coordinate `P₂`
(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor`).

Summed over the chart terms of `P` and a partition of unity `θⱼ` on `N`, the principal symbol of
the classical approximation of `P ⊗ 1` is therefore `∑ᵢⱼ cᵢⱼ σ_m(Op_{eᵢ}(aᵢ)) ⊗ 1` with scalars
`cᵢⱼ ≥ 0`, and likewise for `1 ⊗ Q`. Where the chart principal symbols are nonnegative multiples
`ρᵢ σ_P` of the principal symbol of `P`, as for a decomposition of `P` by a partition of unity,
this is `c σ_P ⊗ 1` with `c ≥ 0`: the rescaled form in which the external product block of the
approximations is positive relative to the uncut block of `σ_P` and `σ_Q`
(`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left`). That
positivity is what the equivariant-index comparison
`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral` asks of the
principal symbol of an approximation.

The principal symbol of `Q_ε` is read off its chart symbol
(`OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization`): the principal
symbol of the cut-off lift is the cut-off lift of `σ(a) ⊗ 1`
(`TauCeti.ClassicalSymbol.principal_conicLift`), the product frames `t₀ ⊠ τ`, `t₁ ⊠ τ` read pure
tensors as pure tensors (`Bundle.Trivialization.continuousLinearMapAt_externalTensor_tmul`), and
the first block of the frequency of `ζ` in `c` is the frequency of `ξ` in `e`
(`TauCeti.fst_finAddEquivProd_toDual_symm_comp_inverse_mvfderiv`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (principal
  symbols as functions on the cotangent bundle).
-/

public section

noncomputable section

open Bundle Set Function TauCeti WithLp
open Bundle.Trivialization (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor)
open scoped ContDiff Manifold TensorProduct Distributions

namespace TauCeti

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]

attribute [local instance] prodEuclideanChartedSpace

section ProductChart

variable [T2Space M] [T2Space N] {m : ℝ}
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
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)]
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

include he he'

/-- **The principal symbol of the product-chart approximation of a chart term of `P ⊗ 1`.** Let
`Op_e(a)` be a chart term of `P : Γ(E₀) → Γ(E₁)`, localized by `φ` and `ψ`, and let `θ`, `θ'` be
cutoffs in a chart `e'` of `N` with `θ' = 1` on the support of `θ`. Let `Q_ε` be the chart
quantization in the product chart `c = e.prodEuclidean e'`, localized by `φ ⊠ θ` and `ψ ⊠ θ'`, of
the lift of `a ⊗ 1` along the first coordinate `P₁` cut off near the axis `P₁ ζ = 0`. At a point
`p` of the source of `c` and a covector `ζ` at `p` with frequency `η` in `c`,

`σ_m(Q_ε)(p, ζ) = θ(e' p.2) χ(‖P₁ η‖² / (ε² ‖η‖²)) · σ_m(Op_e(a))(p.1, ξ) ⊗ 1`,

where `ξ` is the component of `ζ` on `M`, `P₁ η` is the first block of `η`, and `s ⊗ 1` is the
lift `TauCeti.sectionLiftFstCotangentSymbol`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet) (hθθ' : EqOn θ' 1 (support θ))
    (a : ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ
          (image_tsupport_subset_of_forall_eq_one
            (fun _ hx ↦ hθθ'.closure θ'.continuous continuous_one hx) hθ'))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ')
        ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e' p.2) * χ (‖(EuclideanSpace.finAddEquivProd
          ((InnerProductSpace.toDual ℝ (CoordinateSpace (n + n'))).symm (ζ.comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace (n + n')) (e.prodEuclidean e') p).inverse))).1‖ ^ 2 /
          (ε ^ 2 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace (n + n'))).symm
            (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n + n')) (e.prodEuclidean e') p).inverse)‖ ^ 2))
          : ℝ) : ℂ) •
        sectionLiftFstCotangentSymbol F (sectionClassicalPrincipalSymbol m
          (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a)) p ζ := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [LinearMap.smul_apply, sectionLiftFstCotangentSymbol_tmul]
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace (n + n'))).symm
    (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n + n')) (e.prodEuclidean e') p).inverse) with hη
  obtain ⟨hx, hy⟩ : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _
      _ hp, OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _
      _ _ _ _ hx, ← hη, ← fst_finAddEquivProd_toDual_symm_comp_inverse_mvfderiv
        (IsManifold.maximalAtlas_subset_of_le (by simp) he)
        (IsManifold.maximalAtlas_subset_of_le (by simp) he') hp]
  simp only [ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_rTensor, OpenPartialHomeomorph.prodEuclideanCutoff_apply,
    OpenPartialHomeomorph.prodEuclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, WithLp.fstL_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    EuclideanSpace.fst_finAddLinearIsometryEquivProd]
  rw [← hη]
  set A := a.principal.coefficient (e p.1, (EuclideanSpace.finAddEquivProd η).1)
  set c := χ (‖(EuclideanSpace.finAddEquivProd η).1‖ ^ 2 / (ε ^ 2 * ‖η‖ ^ 2))
  by_cases h0 : φ (e p.1) * ψ (e p.1) * θ (e' p.2) = 0
  · -- Where one of the cutoffs vanishes, both sides vanish.
    have h : φ (e p.1) * θ (e' p.2) * (ψ (e p.1) * θ' (e' p.2)) = 0 := by
      linear_combination θ' (e' p.2) * h0
    rw [h, Complex.ofReal_zero, zero_smul]
    rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  obtain ⟨hφψ, hθ⟩ := mul_ne_zero_iff.1 h0
  -- Elsewhere `θ' = 1` and `p` lies in the base sets of the frames.
  have hθ'1 : θ' (e' p.2) = 1 := hθθ' hθ
  have hxt₀ : p.1 ∈ t₀.baseSet :=
    hψ ⟨e p.1, subset_tsupport _ (right_ne_zero_of_mul hφψ), e.left_inv hx⟩
  have hxt₁ : p.1 ∈ t₁.baseSet :=
    hφ ⟨e p.1, subset_tsupport _ (left_ne_zero_of_mul hφψ), e.left_inv hx⟩
  have hyτ : p.2 ∈ τ.baseSet :=
    hθ' ⟨e' p.2, subset_tsupport _ (by simp [hθ'1]), e'.left_inv hy⟩
  have hp₁ : p ∈ (t₁.externalTensor ℂ τ).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hxt₁, hyτ⟩
  rw [Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hxt₀, hyτ⟩,
    smul_apply, ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    ← Complex.coe_smul, ← Trivialization.symmL_apply (R := ℂ) _ hp₁, map_smul,
    Trivialization.symmL_apply _ hp₁, Trivialization.externalTensor_symm_apply_tmul ⟨hxt₁, hyτ⟩,
    ← τ.symmL_apply (R := ℂ) hyτ, τ.symmL_continuousLinearMapAt hyτ, hθ'1, smul_smul,
    ← ExternalTensor.smul_tmul', smul_smul]
  congr 1
  push_cast
  ring

end ProductChart

section ProductChartSnd

variable [T2Space M] [T2Space N] {m : ℝ}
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
  [VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)]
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

include he he'

/-- **The principal symbol of the product-chart approximation of a chart term of `1 ⊗ Q`.** Let
`Op_{e'}(b)` be a chart term of `Q : Γ(F₀) → Γ(F₁)`, localized by `φ` and `ψ`, and let `θ`, `θ'`
be cutoffs in a chart `e` of `M` with `θ' = 1` on the support of `θ`. Let `Q_ε` be the chart
quantization in the product chart `c = e.prodEuclidean e'`, localized by `θ ⊠ φ` and `θ' ⊠ ψ`, of
the lift of `1 ⊗ b` along the second coordinate `P₂` cut off near the axis `P₂ ζ = 0`. At a point
`p` of the source of `c` and a covector `ζ` at `p` with frequency `η` in `c`,

`σ_m(Q_ε)(p, ζ) = θ(e p.1) χ(‖P₂ η‖² / (ε² ‖η‖²)) · 1 ⊗ σ_m(Op_{e'}(b))(p.2, ξ')`,

where `ξ'` is the component of `ζ` on `N`, `P₂ η` is the second block of `η`, and `1 ⊗ s` is the
lift `TauCeti.sectionLiftSndCotangentSymbol`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet) (hθθ' : EqOn θ' 1 (support θ))
    (b : ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
          (image_tsupport_subset_of_forall_eq_one
            (fun _ hx ↦ hθθ'.closure θ'.continuous continuous_one hx) hθ') hφ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ)
        ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e p.1) * χ (‖(EuclideanSpace.finAddEquivProd
          ((InnerProductSpace.toDual ℝ (CoordinateSpace (n + n'))).symm (ζ.comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace (n + n')) (e.prodEuclidean e') p).inverse))).2‖ ^ 2 /
          (ε ^ 2 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace (n + n'))).symm
            (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n + n')) (e.prodEuclidean e') p).inverse)‖ ^ 2))
          : ℝ) : ℂ) •
        sectionLiftSndCotangentSymbol E (sectionClassicalPrincipalSymbol m
          (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b)) p ζ := by
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [LinearMap.smul_apply, sectionLiftSndCotangentSymbol_tmul]
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace (n + n'))).symm
    (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n + n')) (e.prodEuclidean e') p).inverse) with hη
  obtain ⟨hx, hy⟩ : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _
      _ hp, OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _
      _ _ _ _ hy, ← hη, ← snd_finAddEquivProd_toDual_symm_comp_inverse_mvfderiv
        (IsManifold.maximalAtlas_subset_of_le (by simp) he)
        (IsManifold.maximalAtlas_subset_of_le (by simp) he') hp]
  simp only [ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_lTensor, OpenPartialHomeomorph.prodEuclideanCutoff_apply,
    OpenPartialHomeomorph.prodEuclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, WithLp.sndL_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    EuclideanSpace.snd_finAddLinearIsometryEquivProd]
  rw [← hη]
  set B := b.principal.coefficient (e' p.2, (EuclideanSpace.finAddEquivProd η).2)
  set c := χ (‖(EuclideanSpace.finAddEquivProd η).2‖ ^ 2 / (ε ^ 2 * ‖η‖ ^ 2))
  by_cases h0 : φ (e' p.2) * ψ (e' p.2) * θ (e p.1) = 0
  · -- Where one of the cutoffs vanishes, both sides vanish.
    have h : θ (e p.1) * φ (e' p.2) * (θ' (e p.1) * ψ (e' p.2)) = 0 := by
      linear_combination θ' (e p.1) * h0
    rw [h, Complex.ofReal_zero, zero_smul]
    rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  obtain ⟨hφψ, hθ⟩ := mul_ne_zero_iff.1 h0
  -- Elsewhere `θ' = 1` and `p` lies in the base sets of the frames.
  have hθ'1 : θ' (e p.1) = 1 := hθθ' hθ
  have hyτ₀ : p.2 ∈ τ₀.baseSet :=
    hψ ⟨e' p.2, subset_tsupport _ (right_ne_zero_of_mul hφψ), e'.left_inv hy⟩
  have hyτ₁ : p.2 ∈ τ₁.baseSet :=
    hφ ⟨e' p.2, subset_tsupport _ (left_ne_zero_of_mul hφψ), e'.left_inv hy⟩
  have hxt : p.1 ∈ t.baseSet :=
    hθ' ⟨e p.1, subset_tsupport _ (by simp [hθ'1]), e.left_inv hx⟩
  have hp₁ : p ∈ (t.externalTensor ℂ τ₁).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hxt, hyτ₁⟩
  rw [Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hxt, hyτ₀⟩,
    smul_apply, ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    ← Complex.coe_smul, ← Trivialization.symmL_apply (R := ℂ) _ hp₁, map_smul,
    Trivialization.symmL_apply _ hp₁, Trivialization.externalTensor_symm_apply_tmul ⟨hxt, hyτ₁⟩,
    ← t.symmL_apply (R := ℂ) hxt, t.symmL_continuousLinearMapAt hxt, hθ'1, smul_smul,
    ExternalTensor.tmul_smul, smul_smul]
  congr 1
  push_cast
  ring

end ProductChartSnd

end TauCeti
