/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Prod
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The principal symbols of the product-chart approximations of `P ⊗ 1` and `1 ⊗ Q`

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts `c = e.prodEuclidean e'` (`TauCeti.prodEuclideanChartedSpace`). Let
`Op_e(a) = e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a` be a chart term, localized by cutoffs
`φ` and `ψ` in a chart `e` of `M`, of an operator `P : Γ(E₀) → Γ(E₁)` between bundles over `M`,
and let `F` be a bundle over `N` with a trivialization `τ` over a chart `e'`. The chart term
`s ⊠ u ↦ Op_e(a) s ⊠ θ u` of the amplified operator `P ⊗ 1` is approximated, on `M × N`, by the
chart quantization `Q_ε` in `c` and the frames `t₀ ⊠ τ`, `t₁ ⊠ τ`, with cutoffs `φ ⊠ θ` and
`ψ ⊠ θ'`, of the lift of `a ⊗ 1` along the first coordinate `P₁` of `ℝⁿ⁺ⁿ' = ℝⁿ × ℝⁿ'`, cut off near
the axis `P₁ ζ = 0` (`TauCeti.ClassicalSymbol.conicLift`); this classical operator of order `m` is
`O(ε ^ m)` close to the chart term on pure tensors
(`TauCeti.exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le`).

This file computes the principal symbol of `Q_ε` on the cotangent bundle of `M × N`. At a point
`p = (x, y)` of the source of `c` and a covector `ζ` with components `ξ` on `M` and `η` on `N`
(`TauCeti.prodCotangentFst`, `TauCeti.prodCotangentSnd`),

`σ_m(Q_ε)(p, ζ) = θ(e' y) θ'(e' y) χ(|ξ|ₑ² / (ε² (|ξ|ₑ² + |η|ₑ'²))) σ_m(Op_e(a))(x, ξ) ⊗ 1`

(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor`),
where `|ξ|ₑ` and `|η|ₑ'` are the norms of the frequencies of `ξ` and `η` in the charts `e` and `e'`,
and `· ⊗ 1` is the lift of a function on the cotangent bundle of `M` to the external tensor
products (`TauCeti.sectionLiftFstCotangentSymbol`). So the principal symbol of the approximation
is the principal symbol of the chart term, lifted to the product, localized in `N`, and cut off by
a conic cutoff in the chart frequencies: it vanishes on the cone `4 |ξ|ₑ² ≤ ε² (|ξ|ₑ² + |η|ₑ'²)`
around the covectors with `ξ = 0`
(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_eq_zero`)
and is the uncut lift `θ(e' y) θ'(e' y) σ_m(Op_e(a))(x, ξ) ⊗ 1` on the cone
`ε² (|ξ|ₑ² + |η|ₑ'²) ≤ 2 |ξ|ₑ²`
(`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_of_le`).
For `ε ^ 2 ≤ 1` the latter cone contains the covectors with `|η|ₑ' ≤ |ξ|ₑ`. The same holds for the
approximations of the chart terms `s ⊠ u ↦ θ s ⊠ Op_{e'}(b) u` of `1 ⊗ Q`, with the lift
`1 ⊗ σ_m(Op_{e'}(b))(y, η)` (`TauCeti.sectionLiftSndCotangentSymbol`) and the conic cutoff in
`|η|ₑ'` (`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor`
and its two corollaries).

These are the terms of the principal symbol of a classical approximation of `P ⊗ 1` on `M × N`
that sums the `Q_ε` over the chart terms of `P` and a partition of unity on `N`; that sum is not
formed here. For nonnegative cutoffs and chart terms that localize the principal symbol of `P`,
each term is a nonnegative multiple of `σ_m(P)(x, ξ) ⊗ 1`, so an external product block
`[[P ⊗ 1, -(1 ⊗ Q*)], [1 ⊗ Q, P* ⊗ 1]]` approximated in this way has a principal symbol of the
form `[[c₁ σ_P ⊗ 1, -c₂ (1 ⊗ σ_Q*)], [c₂ (1 ⊗ σ_Q), c₁ σ_P* ⊗ 1]]` with scalars `c₁, c₂ ≥ 0`. Such
blocks are positive relative to Atiyah and Singer's block wherever one of the scalars is positive
on an invertible factor (`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply`).

The proof reads the principal symbol of a chart quantization between bundles off its chart
principal symbol
(`OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization`), which is the
lifted principal symbol (`TauCeti.ClassicalSymbol.principal_conicLift`,
`TauCeti.ClassicalSymbol.coefficient_principal_rTensor`), and identifies the blocks of the
frequency of `ζ` in the product chart with the frequencies of `ξ` and `η` in `e` and `e'`
(`TauCeti.finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean`), so that the norm
of the former is `|ξ|ₑ² + |η|ₑ'²`. The product frames read `v ⊗ w` as `t₀ v ⊗ τ w`
(`Bundle.Trivialization.continuousLinearMapAt_externalTensor_tmul`).

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor`,
  `TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor`:
  the principal symbols of the product-chart approximations of the chart terms of `P ⊗ 1` and
  `1 ⊗ Q`.
* `..._rTensor_of_le`, `..._lTensor_of_le`: on the cone where the conic cutoff is `1`, they are
  the uncut lifts of the principal symbols of the chart terms.
* `..._rTensor_eq_zero`, `..._lTensor_eq_zero`: they vanish on the cone around the axis.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (principal
  symbols of pseudodifferential operators between bundles).
-/

public section

noncomputable section

open Bundle Set Function WithLp
open Bundle.Trivialization (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor)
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
  [∀ y, Module ℂ (F y)] [∀ y, TopologicalSpace (F y)] [FiberBundle G F] [VectorBundle ℂ G F]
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
  {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
  (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
  (hθ : e'.symm '' tsupport θ ⊆ τ.baseSet) (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet)
  (a : ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n')))
  {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)

include he he'

/-- **The principal symbol of the product-chart approximation of a chart term of `P ⊗ 1`.** Let
`Q_ε` be the chart quantization in the product chart `c = e.prodEuclidean e'` and the frames
`t₀ ⊠ τ`, `t₁ ⊠ τ`, with cutoffs `φ ⊠ θ` and `ψ ⊠ θ'`, of the lift of `a ⊗ 1` along the first
coordinate, cut off near the axis (`TauCeti.ClassicalSymbol.conicLift`). At a point `p = (x, y)`
of the source of `c` and a covector `ζ` with components `ξ` on `M` and `η` on `N`,

`σ_m(Q_ε)(p, ζ) = θ(e' y) θ'(e' y) χ(|ξ|ₑ² / (ε² (|ξ|ₑ² + |η|ₑ'²))) σ_m(Op_e(a))(x, ξ) ⊗ 1`,

where `|ξ|ₑ` and `|η|ₑ'` are the norms of the frequencies of `ξ` and `η` in the charts `e`, `e'`
and `Op_e(a)` is the chart quantization of `a` in `e` and the frames `t₀`, `t₁`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ')
        ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e' p.2) * θ' (e' p.2) *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
                ((prodCotangentFst p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2))) : ℝ) : ℂ) •
        sectionLiftFstCotangentSymbol F (sectionClassicalPrincipalSymbol m
          (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a)) p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  have he₁ := IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he
  have he₁' := IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he'
  have hp' : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  have hF := finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean he₁ he₁' hp ζ
  have hN := norm_toDual_symm_comp_inverse_mvfderiv_prodEuclidean_sq he₁ he₁' hp ζ
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _ _
    hp, LinearMap.smul_apply, sectionLiftFstCotangentSymbol_tmul,
    OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _ _
    hp'.1]
  -- The point and the frequency of `ζ` in the product chart have the blocks `(e x, e' y)` and the
  -- frequencies of `ξ` and `η`, so the lifted principal symbol is the cut-off `σ(a)(e x, ξₑ) ⊗ 1`.
  simp only [ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_rTensor, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    WithLp.fstL_apply, EuclideanSpace.fst_finAddLinearIsometryEquivProd,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply, OpenPartialHomeomorph.prodEuclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply, hF, hN]
  rw [← ExternalTensor.smul_tmul', smul_smul, ← Complex.ofReal_mul]
  by_cases h0 : φ (e p.1) * θ (e' p.2) * (ψ (e p.1) * θ' (e' p.2)) = 0
  · simp only [mul_eq_zero] at h0
    rcases h0 with (h | h) | (h | h) <;> simp [h]
  -- Where the cutoffs do not vanish, `x` and `y` lie in the base sets of the frames.
  simp only [mul_eq_zero, not_or] at h0
  have hx₁ : p.1 ∈ t₁.baseSet := by
    simpa [e.left_inv hp'.1] using hφ ⟨_, subset_tsupport _ h0.1.1, rfl⟩
  have hx₀ : p.1 ∈ t₀.baseSet := by
    simpa [e.left_inv hp'.1] using hψ ⟨_, subset_tsupport _ h0.2.1, rfl⟩
  have hy : p.2 ∈ τ.baseSet := by
    simpa [e'.left_inv hp'.2] using hθ ⟨_, subset_tsupport _ h0.1.2, rfl⟩
  have hp₁ : p ∈ (t₁.externalTensor ℂ τ).baseSet := by
    rw [Trivialization.baseSet_externalTensor]; exact ⟨hx₁, hy⟩
  -- In the product frames `v ⊗ w` is read as `t₀ v ⊗ τ w`, and `(σ(a) ⊗ 1)` acts on the first
  -- factor only.
  rw [Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hx₀, hy⟩, smul_apply,
    ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    ← Trivialization.symmL_apply (R := ℂ) _ hp₁, ← Complex.coe_smul, map_smul,
    Trivialization.symmL_apply (R := ℂ) _ hp₁, Trivialization.externalTensor_symm_apply_tmul
      ⟨hx₁, hy⟩, ← Trivialization.symmL_apply (R := ℂ) τ hy, τ.symmL_continuousLinearMapAt hy,
    smul_smul, ← Complex.ofReal_mul]
  congr 2
  ring

/-- **Away from the axis, the approximation of a chart term of `P ⊗ 1` has the uncut principal
symbol.** On the cone `ε² (|ξ|ₑ² + |η|ₑ'²) ≤ 2 |ξ|ₑ²` of covectors `ζ` whose component `ξ` on `M`
is nonzero, the principal symbol of `Q_ε` is `θ(e' y) θ'(e' y) σ_m(Op_e(a))(x, ξ) ⊗ 1`. For
`ε ^ 2 ≤ 1` this cone contains the covectors with `|η|ₑ' ≤ |ξ|ₑ`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_of_le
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
        ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e' p.2) * θ' (e' p.2) : ℝ) : ℂ) • sectionLiftFstCotangentSymbol F
        (sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a)) p
          ζ := by
  have hp' : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  have hξ' := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he) hp'.1 hξ)
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    he he' t₀ t₁ τ hφ hψ hθ hθ' a χ f hε hR hp ζ, χ.apply_eq_one_of_one_div_two_le, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Near the axis, the approximation of a chart term of `P ⊗ 1` has principal symbol `0`.** On
the cone `4 |ξ|ₑ² ≤ ε² (|ξ|ₑ² + |η|ₑ'²)` around the covectors with `ξ = 0`, the principal symbol of
`Q_ε` vanishes. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_eq_zero
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ}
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
        ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ = 0 := by
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    he he' t₀ t₁ τ hφ hψ hθ hθ' a χ f hε hR hp ζ, χ.apply_eq_zero_of_le_one_div_four
      (div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)), mul_zero,
    Complex.ofReal_zero, zero_smul]

end Fst

section Snd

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
  {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
  (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
  (hθ : e.symm '' tsupport θ ⊆ t.baseSet) (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet)
  (b : ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
  (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)

include he he'

/-- **The principal symbol of the product-chart approximation of a chart term of `1 ⊗ Q`.** Let
`Q_ε` be the chart quantization in the product chart `c = e.prodEuclidean e'` and the frames
`t ⊠ τ₀`, `t ⊠ τ₁`, with cutoffs `θ ⊠ φ` and `θ' ⊠ ψ`, of the lift of `1 ⊗ b` along the second
coordinate, cut off near the axis (`TauCeti.ClassicalSymbol.conicLift`). At a point `p = (x, y)`
of the source of `c` and a covector `ζ` with components `ξ` on `M` and `η` on `N`,

`σ_m(Q_ε)(p, ζ) = θ(e x) θ'(e x) χ(|η|ₑ'² / (ε² (|ξ|ₑ² + |η|ₑ'²))) 1 ⊗ σ_m(Op_e'(b))(y, η)`,

where `|ξ|ₑ` and `|η|ₑ'` are the norms of the frequencies of `ξ` and `η` in the charts `e`, `e'`
and `Op_e'(b)` is the chart quantization of `b` in `e'` and the frames `τ₀`, `τ₁`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ)
        ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e p.1) * θ' (e p.1) *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
                ((prodCotangentFst p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2))) : ℝ) : ℂ) •
        sectionLiftSndCotangentSymbol E (sectionClassicalPrincipalSymbol m
          (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b)) p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  have he₁ := IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he
  have he₁' := IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he'
  have hp' : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  have hF := finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean he₁ he₁' hp ζ
  have hN := norm_toDual_symm_comp_inverse_mvfderiv_prodEuclidean_sq he₁ he₁' hp ζ
  refine ExternalTensor.linearMap_ext fun u w ↦ ?_
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _ _
    hp, LinearMap.smul_apply, sectionLiftSndCotangentSymbol_tmul,
    OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _ _
    hp'.2]
  -- The point and the frequency of `ζ` in the product chart have the blocks `(e x, e' y)` and the
  -- frequencies of `ξ` and `η`, so the lifted principal symbol is the cut-off
  -- `1 ⊗ σ(b)(e' y, ηₑ')`.
  simp only [ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_lTensor, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    WithLp.sndL_apply, EuclideanSpace.snd_finAddLinearIsometryEquivProd,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply, OpenPartialHomeomorph.prodEuclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply, hF, hN]
  rw [← ExternalTensor.tmul_smul, smul_smul, ← Complex.ofReal_mul]
  by_cases h0 : θ (e p.1) * φ (e' p.2) * (θ' (e p.1) * ψ (e' p.2)) = 0
  · simp only [mul_eq_zero] at h0
    rcases h0 with (h | h) | (h | h) <;> simp [h]
  -- Where the cutoffs do not vanish, `x` and `y` lie in the base sets of the frames.
  simp only [mul_eq_zero, not_or] at h0
  have hx : p.1 ∈ t.baseSet := by
    simpa [e.left_inv hp'.1] using hθ ⟨_, subset_tsupport _ h0.1.1, rfl⟩
  have hy₁ : p.2 ∈ τ₁.baseSet := by
    simpa [e'.left_inv hp'.2] using hφ ⟨_, subset_tsupport _ h0.1.2, rfl⟩
  have hy₀ : p.2 ∈ τ₀.baseSet := by
    simpa [e'.left_inv hp'.2] using hψ ⟨_, subset_tsupport _ h0.2.2, rfl⟩
  have hp₁ : p ∈ (t.externalTensor ℂ τ₁).baseSet := by
    rw [Trivialization.baseSet_externalTensor]; exact ⟨hx, hy₁⟩
  -- In the product frames `v ⊗ w` is read as `t v ⊗ τ₀ w`, and `(1 ⊗ σ(b))` acts on the second
  -- factor only.
  rw [Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hx, hy₀⟩, smul_apply,
    ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    ← Trivialization.symmL_apply (R := ℂ) _ hp₁, ← Complex.coe_smul, map_smul,
    Trivialization.symmL_apply (R := ℂ) _ hp₁, Trivialization.externalTensor_symm_apply_tmul
      ⟨hx, hy₁⟩, ← Trivialization.symmL_apply (R := ℂ) t hx, t.symmL_continuousLinearMapAt hx,
    ExternalTensor.tmul_smul, smul_smul, ← Complex.ofReal_mul]
  congr 2
  ring

/-- **Away from the axis, the approximation of a chart term of `1 ⊗ Q` has the uncut principal
symbol.** On the cone `ε² (|ξ|ₑ² + |η|ₑ'²) ≤ 2 |η|ₑ'²` of covectors `ζ` whose component `η` on `N`
is nonzero, the principal symbol of `Q_ε` is `θ(e x) θ'(e x) 1 ⊗ σ_m(Op_e'(b))(y, η)`. For
`ε ^ 2 ≤ 1` this cone contains the covectors with `|ξ|ₑ ≤ |η|ₑ'`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_of_le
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
        ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e p.1) * θ' (e p.1) : ℝ) : ℂ) • sectionLiftSndCotangentSymbol E
        (sectionClassicalPrincipalSymbol m (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b)) p
          ζ := by
  have hp' : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  have hη' := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he') hp'.2 hη)
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    he he' t τ₀ τ₁ hφ hψ hθ hθ' b χ f hε hR hp ζ, χ.apply_eq_one_of_one_div_two_le, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Near the axis, the approximation of a chart term of `1 ⊗ Q` has principal symbol `0`.** On the
cone `4 |η|ₑ'² ≤ ε² (|ξ|ₑ² + |η|ₑ'²)` around the covectors with `η = 0`, the principal symbol of
`Q_ε` vanishes. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_eq_zero
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ}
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
        ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ = 0 := by
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    he he' t τ₀ τ₁ hφ hψ hθ hθ' b χ f hε hR hp ζ, χ.apply_eq_zero_of_le_one_div_four
      (div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)), mul_zero,
    Complex.ofReal_zero, zero_smul]

end Snd

end TauCeti
