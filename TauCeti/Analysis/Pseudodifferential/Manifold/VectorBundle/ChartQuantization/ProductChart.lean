/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Prod.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Quantization.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.ConicLift
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.CutoffFrame
import TauCeti.Algebra.GroupWithZero.Indicator

/-!
# Chart operators of one factor of a product, read in product charts

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts `c = e.prodEuclidean e'` (`TauCeti.prodEuclideanChartedSpace`). Let `E₀`, `E₁` be
smooth complex bundles over `M`, `F` one over `N`, and let
`Op_e(a) = e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a` be a chart term of an operator
`P : Γ(E₀) → Γ(E₁)`. On sections of the external tensor products `E₀ ⊠ F → E₁ ⊠ F`, the
amplified operator `P ⊗ 1` acts on a pure tensor `s ⊠ u` by `P s ⊠ u`; localizing it in a chart
`e'` of `N` by a cutoff `θ` gives the chart term `s ⊠ u ↦ Op_e(a) s ⊠ θ u`, extended linearly to
the finite sums `σ = ∑ₖ sₖ ⊠ uₖ` of pure tensors. This file reads that term in the product chart `c`
and the product frames `t₀ ⊠ τ`, `t₁ ⊠ τ` (`Bundle.Trivialization.externalTensor`), and compares
it with a classical operator on `M × N`, on all such finite sums.

* **The chart decomposition is exact**
  (`TauCeti.prodEuclidean_sectionCutoffPushforwardSchwartz_sum_sectionChartQuantization_tmul`). Let
  `θ' = 1` on the support of `θ`. Read in `c` through a cutoff equal to `1` on the support of the
  product cutoff `φ ⊠ θ`, the section `∑ₖ Op_e(a) sₖ ⊠ θ uₖ` is
  `(φ ⊠ θ) · Op((a ⊗ 1) ∘ (P₁ × P₁)) v`, where `v` is the reading of `σ` through `ψ ⊠ θ'`,
  `P₁` is the first coordinate of `ℝⁿ⁺ⁿ' = ℝⁿ × ℝⁿ'`
  (`EuclideanSpace.finAddLinearIsometryEquivProd`), and `a ⊗ 1` is the symbol
  `TauCeti.ClassicalSymbol.rTensor` with values in operators `V₀ ⊗ G → V₁ ⊗ G` of the model
  fibres. The lifted coefficient `(a ⊗ 1) ∘ (P₁ × P₁)` is not a symbol on `ℝⁿ⁺ⁿ'`.
* **The cut-off lift is `O(ε ^ m)` close**
  (`TauCeti.exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le`).
  Replacing the lifted coefficient by its lift cut off near the axis `P₁ ζ = 0`
  (`TauCeti.ClassicalSymbol.conicLift`), which is a classical symbol on `ℝⁿ⁺ⁿ'`, gives the
  chart quantization `Q_ε` in `c` of a classical symbol of order `m`, a classical
  pseudodifferential operator `Γ(E₀ ⊠ F) → Γ(E₁ ⊠ F)` on `M × N`. For `m ≥ 0` and fixed chart
  data, the reading of `∑ₖ Op_e(a) sₖ ⊠ θ uₖ - Q_ε σ` in `H^{r - m}(ℝⁿ⁺ⁿ')` is at most
  `C ε ^ m` times the reading of `σ` in `H^r(ℝⁿ⁺ⁿ')`, uniformly in the conic cutoff, the
  frequency cutoff, `ε > 0`, `R ≥ max 1 ε⁻¹` and the finite sum `σ`. For `m = 1` and `r = 1` this
  is the bound `C ε` from `H¹` to `L²`.

The same holds for the chart terms `s ⊠ u ↦ θ s ⊠ Op_{e'}(b) u` of `1 ⊗ Q`, with the symbol
`1 ⊗ b` (`TauCeti.ClassicalSymbol.lTensor`) and the second coordinate `P₂`
(`TauCeti.prodEuclidean_sectionCutoffPushforwardSchwartz_sum_tmul_sectionChartQuantization`,
`TauCeti.exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_lTensor_le`).

These are the Euclidean comparisons of
`TauCeti.Analysis.Pseudodifferential.Quantization.ProductChart` carried to sections of external
tensor products, on finite sums of pure tensors. Summing these comparisons over the charts of `P`
and a partition of unity on `N` compares `P ⊗ 1` with a classical operator on `M × N`; that sum is
not formed here.

Such a comparison lives in the product chart: if `σ'` is nonzero only where the pullbacks of the
output cutoffs `φ` and `θ` are, then `σ' - Q σ`, for a chart quantization `Q` in `c` with output
cutoff `φ ⊠ θ`, is nonzero only where the pullback of a product cutoff `Ξ₁ ⊠ Ξ₂` equal to `1` on the
supports of `φ` and `θ` is `1`
(`TauCeti.cutoffPullback_prodEuclideanCutoff_eq_one_of_sub_sectionChartQuantization_apply_ne_zero`).

Along the way the chart term of `P` is read in its own chart
(`OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_sectionChartQuantization`), and the
uncut lift of `a ⊗ 1` acts on the slices of a reading
(`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv`), where
`(a ⊗ 1) (v ⊗ w) = a v ⊗ w` (`TauCeti.ProjectiveTensor.mapL_id_comp_tmulL_flip`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Bundle Set Function TauCeti WithLp MeasureTheory
open Bundle.Trivialization (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor)
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap FourierTransform

namespace TauCeti

/-- The product cutoff `ψ ⊠ θ'` read in the coordinates
`EuclideanSpace.finAddLinearIsometryEquivProd` of `ℝⁿ⁺ⁿ'`. -/
private theorem coe_prodEuclideanCutoff {n n' : ℕ} {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')} (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ⇑(e.prodEuclideanCutoff e' ψ θ') = fun z ↦
      ψ (EuclideanSpace.finAddLinearIsometryEquivProd z).fst *
        θ' (EuclideanSpace.finAddLinearIsometryEquivProd z).snd :=
  funext fun z ↦ by
    rw [OpenPartialHomeomorph.prodEuclideanCutoff_apply,
      EuclideanSpace.fst_finAddLinearIsometryEquivProd,
      EuclideanSpace.snd_finAddLinearIsometryEquivProd]

section ProductChart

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
  [∀ y, Module ℝ (F y)] [∀ y, Module ℂ (F y)] [∀ y, TopologicalSpace (F y)]
  [FiberBundle G F] [VectorBundle ℝ G F] [VectorBundle ℂ G F]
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

include he he'

variable (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
  (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
  (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ]

omit [∀ y, Module ℝ (F y)] [VectorBundle ℝ G F] in
/-- The slice at `y` of the reading of `∑ₖ sₖ ⊠ uₖ` through `ψ ⊠ θ'`, in the coordinates
`EuclideanSpace.finAddLinearIsometryEquivProd`, is the sum over `k` of `θ'(y)` times the reading of
`sₖ` through `ψ` tensored with the reading `τ(uₖ(e'⁻¹ y))` of `uₖ`. -/
private theorem withLpSliceLeftCLM_sectionCutoffPushforwardSchwartz_sum_tmul
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet)
    {θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
    (hσ : ∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E₀ F p))
    (y : CoordinateSpace n') :
    SchwartzMap.withLpSliceLeftCLM ℂ y
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ) (n := n) (n' := n')
          ).symm.toContinuousLinearEquiv
        ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
          (e.prodEuclideanCutoff e' ψ θ')
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ') σ)) =
      ∑ k ∈ S, (θ' y : ℂ) • (e.sectionCutoffPushforwardSchwartz he t₀ ψ hψ (s k)).postcompCLM
        ((ProjectiveTensor.tmulL ℂ V₀ G).flip
          (τ.continuousLinearMapAt ℂ (e'.symm y) (u k (e'.symm y)))) := by
  refine SchwartzMap.ext fun x ↦ ?_
  have hΦ : EuclideanSpace.finAddEquivProd
      (((EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ) (n := n) (n' := n')
        ).symm.toContinuousLinearEquiv : _ ≃L[ℝ] _) (toLp 2 (x, y))) = (x, y) := by
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      EuclideanSpace.finAddEquivProd_finAddLinearIsometryEquivProd_symm_toLp]
  rw [SchwartzMap.withLpSliceLeftCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, sum_apply, OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply,
    OpenPartialHomeomorph.prodEuclidean_symm_apply, hΦ, hσ]
  by_cases hψθ : ψ x = 0 ∨ θ' y = 0
  · rcases hψθ with h | h <;>
      simp only [h, zero_mul, mul_zero, zero_smul, smul_apply, SchwartzMap.postcompCLM_apply,
        OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply, map_zero, smul_zero,
        Complex.ofReal_zero, zero_apply, Finset.sum_const_zero]
  obtain ⟨hψx, hθ'y⟩ := not_or.1 hψθ
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, SchwartzMap.postcompCLM_apply,
    OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
    Trivialization.continuousLinearMapAt_externalTensor_tmul
      ⟨hψ ⟨_, subset_tsupport _ hψx, rfl⟩, hθ' ⟨_, subset_tsupport _ hθ'y, rfl⟩⟩,
    ContinuousLinearMap.flip_apply, ProjectiveTensor.tmulL_apply]
  dsimp only
  simp only [← Complex.coe_smul, ← TensorProduct.smul_tmul', ProjectiveTensor.mk_smul, smul_smul,
    Complex.ofReal_mul, mul_comm]

omit [∀ y, Module ℝ (F y)] [VectorBundle ℝ G F] in
/-- The quantization of the uncut lift of `a ⊗ 1` on the reading of `∑ₖ sₖ ⊠ uₖ` through
`ψ ⊠ θ'` is `θ'(y) ∑ₖ Op(a) vₖ (x) ⊗ τ(uₖ(e'⁻¹ y))` at `z = (x, y)`, for the readings `vₖ` of
the `sₖ` through `ψ`. -/
private theorem quantizeSchwartzValue_rTensor_comp_sectionCutoffPushforwardSchwartz_sum_tmul
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet)
    {θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet)
    (a : ClassicalSymbol n V₀ V₁ m)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
    (hσ : ∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E₀ F p))
    (z : CoordinateSpace (n + n')) :
    quantizeSchwartzValue
        ((a.rTensor G).toSymbol.coefficient ∘
          ((fstL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((fstL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap))
        ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
          (e.prodEuclideanCutoff e' ψ θ')
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ') σ) z =
      (θ' (EuclideanSpace.finAddEquivProd z).2 : ℂ) • ∑ k ∈ S,
        ProjectiveTensor.mk (quantizeSchwartzValue a.toSymbol.coefficient
            (e.sectionCutoffPushforwardSchwartz he t₀ ψ hψ (s k))
            (EuclideanSpace.finAddEquivProd z).1 ⊗ₜ
          τ.continuousLinearMapAt ℂ (e'.symm (EuclideanSpace.finAddEquivProd z).2)
            (u k (e'.symm (EuclideanSpace.finAddEquivProd z).2))) := by
  rw [Symbol.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv,
    EuclideanSpace.snd_finAddLinearIsometryEquivProd,
    EuclideanSpace.fst_finAddLinearIsometryEquivProd,
    withLpSliceLeftCLM_sectionCutoffPushforwardSchwartz_sum_tmul he he' t₀ τ hψ hθ' hσ,
    Symbol.quantizeSchwartzValue_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quantizeSchwartzValue_smul_right,
    Symbol.quantizeSchwartzValue_postcompCLM_of_comp_eq a.toSymbol _
      ((ProjectiveTensor.tmulL ℂ V₁ G).flip _)
      (fun p ↦ by
        rw [ClassicalSymbol.coefficient_rTensor, ProjectiveTensor.mapL_id_comp_tmulL_flip]),
    ContinuousLinearMap.flip_apply, ProjectiveTensor.tmulL_apply]

omit [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
    𝓘(ℝ, CoordinateSpace (n + n'))] in
/-- In a product chart, the section `∑ₖ Op_e(a) sₖ ⊠ θ uₖ` is read, at a point `z = (x, y)` of
the target, as `φ(x) θ(y) ∑ₖ Op(a) vₖ (x) ⊗ τ(uₖ(e'⁻¹ y))`, for the readings `vₖ` of the `sₖ`
through `ψ`. -/
private theorem sectionCutoffPushforwardSchwartz_sum_sectionChartQuantization_tmul_of_mem
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet) (hθθ' : EqOn θ' 1 (support θ))
    {Ξ : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t₁.externalTensor ℂ τ).baseSet)
    (hΞ₁ : EqOn Ξ 1 (support (e.prodEuclideanCutoff e' φ θ))) (a : ClassicalSymbol n V₀ V₁ m)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
    {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G, ExternalTensor ℂ E₁ F⟯}
    (hσ' : ∀ p, σ' p = ∑ k ∈ S, (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a (s k) p.1 ⊗ₜ[ℂ]
      (e'.cutoffPullback he' θ 1 p.2 • u k p.2) : ExternalTensor ℂ E₁ F p))
    {z : CoordinateSpace (n + n')} (hz : z ∈ (e.prodEuclidean e').target) :
    (e.prodEuclidean e').sectionCutoffPushforwardSchwartz
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₁.externalTensor ℂ τ) Ξ hΞ
        σ' z =
      (φ (EuclideanSpace.finAddEquivProd z).1 * θ (EuclideanSpace.finAddEquivProd z).2) •
        ∑ k ∈ S, ProjectiveTensor.mk (quantizeSchwartzValue a.toSymbol.coefficient
            (e.sectionCutoffPushforwardSchwartz he t₀ ψ hψ (s k))
            (EuclideanSpace.finAddEquivProd z).1 ⊗ₜ
          τ.continuousLinearMapAt ℂ (e'.symm (EuclideanSpace.finAddEquivProd z).2)
            (u k (e'.symm (EuclideanSpace.finAddEquivProd z).2))) := by
  obtain ⟨hx, hy⟩ : (EuclideanSpace.finAddEquivProd z).1 ∈ e.target ∧
      (EuclideanSpace.finAddEquivProd z).2 ∈ e'.target := by
    simpa using hz
  have hOp := fun k ↦
    OpenPartialHomeomorph.sectionChartQuantization_apply_symm he _ _ _ _ hφ hψ a (s k) hx
  have hcut : e'.cutoffPullback he' θ 1 (e'.symm (EuclideanSpace.finAddEquivProd z).2) =
      θ (EuclideanSpace.finAddEquivProd z).2 := by
    rw [e'.cutoffPullback_one_apply_of_mem he' _ (e'.map_target hy), e'.right_inv hy]
  rw [OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
    OpenPartialHomeomorph.prodEuclidean_symm_apply]
  by_cases hφθ : φ (EuclideanSpace.finAddEquivProd z).1 = 0 ∨
      θ (EuclideanSpace.finAddEquivProd z).2 = 0
  · -- Then `σ'` vanishes at the point, and so does the right side.
    have h0 : σ' (e.symm (EuclideanSpace.finAddEquivProd z).1,
        e'.symm (EuclideanSpace.finAddEquivProd z).2) = 0 := by
      rcases hφθ with h | h
      · simp only [hσ', hOp, h, zero_smul, map_zero]
        exact Finset.sum_eq_zero fun k _ ↦ ExternalTensor.zero_tmul _
      · simp only [hσ', hcut, h, zero_smul]
        exact Finset.sum_eq_zero fun k _ ↦ ExternalTensor.tmul_zero _
    rw [h0, map_zero, smul_zero]
    rcases hφθ with h | h <;> simp only [h, zero_mul, mul_zero, zero_smul]
  obtain ⟨hφx, hθy⟩ := not_or.1 hφθ
  have hb₁ : e.symm (EuclideanSpace.finAddEquivProd z).1 ∈ t₁.baseSet :=
    hφ ⟨_, subset_tsupport _ hφx, rfl⟩
  have hb₂ : e'.symm (EuclideanSpace.finAddEquivProd z).2 ∈ τ.baseSet :=
    hθ' ⟨_, subset_tsupport _ (by rw [Function.mem_support, hθθ' hθy]; exact one_ne_zero), rfl⟩
  have hΞz : Ξ z = 1 := hΞ₁ (by
    rw [Function.mem_support, OpenPartialHomeomorph.prodEuclideanCutoff_apply]
    exact mul_ne_zero hφx hθy)
  rw [hΞz, one_smul, hσ', map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hb₁, hb₂⟩]
  dsimp only
  rw [hOp k, hcut, Trivialization.continuousLinearMapAt_symmL t₁ hb₁,
    ← Trivialization.coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt ℝ ℂ τ, map_smul,
    Trivialization.coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt ℝ ℂ τ]
  simp only [← Complex.coe_smul, TensorProduct.smul_tmul_smul, ProjectiveTensor.mk_smul,
    Complex.ofReal_mul]

/-- **The chart term of `P ⊗ 1` in a product chart.** Let `Op_e(a)` be the chart quantization of
`a` in the chart `e` of `M` and the frames `t₀`, `t₁`, with cutoffs `φ`, `ψ`, and let `θ`, `θ'` be
cutoffs in the chart `e'` of `N` with `θ' = 1` on the support of `θ` and `e'⁻¹(supp θ')` in the
base set of the frame `τ` of `F`. Let `σ = ∑ₖ sₖ ⊠ uₖ` be a finite sum of pure tensors and
`σ' = ∑ₖ Op_e(a) sₖ ⊠ θ uₖ` (with `θ` read on `N` through `e'`). Read in the product chart
`c = e.prodEuclidean e'` and the frame `t₁ ⊠ τ` through a cutoff `Ξ` equal to `1` on the support of
`φ ⊠ θ`, `σ'` is

`(φ ⊠ θ) · Op((a ⊗ 1) ∘ (P₁ × P₁)) v`,

where `v` is the reading of `σ` in `c` and `t₀ ⊠ τ` through `ψ ⊠ θ'`, and `P₁` is the first
coordinate of `ℝⁿ⁺ⁿ' = ℝⁿ × ℝⁿ'`. -/
theorem prodEuclidean_sectionCutoffPushforwardSchwartz_sum_sectionChartQuantization_tmul
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet) (hθθ' : EqOn θ' 1 (support θ))
    {Ξ : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t₁.externalTensor ℂ τ).baseSet)
    (hΞ₁ : EqOn Ξ 1 (support (e.prodEuclideanCutoff e' φ θ))) (a : ClassicalSymbol n V₀ V₁ m)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
    {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G, ExternalTensor ℂ E₁ F⟯}
    (hσ : ∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E₀ F p))
    (hσ' : ∀ p, σ' p = ∑ k ∈ S, (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a (s k) p.1 ⊗ₜ[ℂ]
      (e'.cutoffPullback he' θ 1 p.2 • u k p.2) : ExternalTensor ℂ E₁ F p))
    (z : CoordinateSpace (n + n')) :
    (e.prodEuclidean e').sectionCutoffPushforwardSchwartz
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₁.externalTensor ℂ τ) Ξ hΞ
        σ' z =
      e.prodEuclideanCutoff e' φ θ z • quantizeSchwartzValue
        ((a.rTensor G).toSymbol.coefficient ∘
          ((fstL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((fstL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap))
        ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
          (e.prodEuclideanCutoff e' ψ θ')
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
            hψ hθ') σ) z := by
  -- Off the target of the product chart both cutoffs vanish.
  by_cases hz : z ∈ (e.prodEuclidean e').target
  swap
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦
        hz ((e.prodEuclideanCutoff e' φ θ).tsupport_subset h),
      zero_smul, OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
      image_eq_zero_of_notMem_tsupport fun h ↦ hz (Ξ.tsupport_subset h), zero_smul]
  rw [sectionCutoffPushforwardSchwartz_sum_sectionChartQuantization_tmul_of_mem he he' t₀ t₁ τ hφ hψ
      hθ' hθθ' hΞ hΞ₁ a hσ' hz,
    quantizeSchwartzValue_rTensor_comp_sectionCutoffPushforwardSchwartz_sum_tmul he he' t₀ τ hψ hθ'
      a hσ z, OpenPartialHomeomorph.prodEuclideanCutoff_apply]
  -- Since `θ θ' = θ`, the factor `θ'` disappears.
  rw [Complex.coe_smul, smul_smul, mul_assoc, ← Pi.mul_apply ⇑θ ⇑θ', hθθ'.mul_eq_left]

/-- The reading of `σ' - Q_ε σ` through `Ξ` is the error of the Euclidean estimate
`TauCeti.Symbol.exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_fstL_le`
on the reading of `σ` through `Ξ'`. -/
private theorem sectionCutoffPushforwardSchwartz_sub_sectionChartQuantization_conicLift_rTensor
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ : e'.symm '' tsupport θ ⊆ τ.baseSet) (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet)
    (hθθ' : EqOn θ' 1 (support θ))
    {Ξ : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t₁.externalTensor ℂ τ).baseSet)
    (hΞ₁ : EqOn Ξ 1 (support (e.prodEuclideanCutoff e' φ θ)))
    {Ξ' : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ' : (e.prodEuclidean e').symm '' tsupport Ξ' ⊆ (t₀.externalTensor ℂ τ).baseSet)
    (hΞ'₁ : EqOn Ξ' 1 (support (e.prodEuclideanCutoff e' ψ θ'))) (a : ClassicalSymbol n V₀ V₁ m)
    (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : 0 < ε)
    (hR₁ : 1 ≤ R)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
    {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G, ExternalTensor ℂ E₁ F⟯}
    (hσ : ∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E₀ F p))
    (hσ' : ∀ p, σ' p = ∑ k ∈ S, (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a (s k) p.1 ⊗ₜ[ℂ]
      (e'.cutoffPullback he' θ 1 p.2 • u k p.2) : ExternalTensor ℂ E₁ F p))
    (z : CoordinateSpace (n + n')) :
    (e.prodEuclidean e').sectionCutoffPushforwardSchwartz
      (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₁.externalTensor ℂ τ) Ξ hΞ
      (σ' - (e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ')
        ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ) z =
      (φ (EuclideanSpace.finAddLinearIsometryEquivProd z).fst *
        θ (EuclideanSpace.finAddLinearIsometryEquivProd z).snd) •
          quantizeSchwartzValue (a.rTensor G).toSymbol.coefficient
            (SchwartzMap.smulLeftCLM _ ψ (SchwartzMap.withLpSliceLeftCLM ℂ
              (EuclideanSpace.finAddLinearIsometryEquivProd z).snd
              (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
                (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                  ).symm.toContinuousLinearEquiv
                ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
                  (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
                  (t₀.externalTensor ℂ τ) Ξ' hΞ' σ))))
            (EuclideanSpace.finAddLinearIsometryEquivProd z).fst -
        (φ (EuclideanSpace.finAddLinearIsometryEquivProd z).fst *
          θ (EuclideanSpace.finAddLinearIsometryEquivProd z).snd) •
          quantizeSchwartzValue ((a.rTensor G).toSymbol.conicLift ((fstL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁).coefficient
            (SchwartzMap.smulLeftCLM _ (fun z ↦
              ψ (EuclideanSpace.finAddLinearIsometryEquivProd z).fst *
                θ' (EuclideanSpace.finAddLinearIsometryEquivProd z).snd)
              ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
                (t₀.externalTensor ℂ τ) Ξ' hΞ' σ)) z := by
  rw [map_sub, sub_apply,
    prodEuclidean_sectionCutoffPushforwardSchwartz_sum_sectionChartQuantization_tmul he he' t₀ t₁ τ
      hφ hψ hθ' hθθ' hΞ hΞ₁ a hσ hσ' z,
    OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_sectionChartQuantization _ _ _ _ _ _ _
      _ hΞ hΞ₁, ClassicalSymbol.toSymbol_conicLift,
    ← OpenPartialHomeomorph.smulLeftCLM_sectionCutoffPushforwardSchwartz _ _ hΞ' _ hΞ'₁ σ,
    coe_prodEuclideanCutoff ψ θ',
    Symbol.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv_smulLeftCLM_mul
      _ _ ψ.contDiff ψ.hasCompactSupport θ'.contDiff θ'.hasCompactSupport,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply,
    EuclideanSpace.fst_finAddLinearIsometryEquivProd,
    EuclideanSpace.snd_finAddLinearIsometryEquivProd]
  -- Since `θ θ' = θ`, the factor `θ'` disappears.
  rw [Complex.coe_smul, smul_smul, mul_assoc, ← Pi.mul_apply ⇑θ ⇑θ', hθθ'.mul_eq_left]

/-- **The classical approximation of the chart term of `P ⊗ 1`.** In the setting of
`TauCeti.prodEuclidean_sectionCutoffPushforwardSchwartz_sum_sectionChartQuantization_tmul`, with `a`
of order `m ≥ 0`, let `Q_ε` be the chart quantization in the product chart and frames, with
cutoffs `φ ⊠ θ` and `ψ ⊠ θ'`, of the lift of `a ⊗ 1` along `P₁` cut off near the axis
`P₁ ζ = 0` (`TauCeti.ClassicalSymbol.conicLift`), a classical operator `Γ(E₀ ⊠ F) → Γ(E₁ ⊠ F)`.
For every real `r` there is `C` such that, for every finite sum of pure tensors
`σ = ∑ₖ sₖ ⊠ uₖ` and `σ' = ∑ₖ Op_e(a) sₖ ⊠ θ uₖ`,

`‖Ξ · (σ' - Q_ε σ)‖_{H^{r - m}} ≤ C ε ^ m ‖Ξ' · σ‖_{H^r}`,

for the readings in the product chart through `Ξ`, equal to `1` on the support of `φ ⊠ θ`, and
`Ξ'`, equal to `1` on the support of `ψ ⊠ θ'`, uniformly in the conic cutoff, the frequency cutoff,
`ε > 0`, `R ≥ max 1 ε⁻¹` and the finite sum. The Sobolev norms are the weighted `L²` norms of
the Fourier transforms. -/
theorem exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le
    (hm : 0 ≤ m)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet) (hθθ' : EqOn θ' 1 (support θ))
    {Ξ : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t₁.externalTensor ℂ τ).baseSet)
    (hΞ₁ : EqOn Ξ 1 (support (e.prodEuclideanCutoff e' φ θ)))
    {Ξ' : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ' : (e.prodEuclidean e').symm '' tsupport Ξ' ⊆ (t₀.externalTensor ℂ τ).baseSet)
    (hΞ'₁ : EqOn Ξ' 1 (support (e.prodEuclideanCutoff e' ψ θ'))) (a : ClassicalSymbol n V₀ V₁ m)
    (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
        {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯},
        (∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = ∑ k ∈ S, (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a (s k) p.1 ⊗ₜ[ℂ]
          (e'.cutoffPullback he' θ 1 p.2 • u k p.2) : ExternalTensor ℂ E₁ F p)) →
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - m) / 2) : ℝ) : ℂ) •
            𝓕 (⇑((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
              (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₁.externalTensor ℂ τ)
              Ξ hΞ (σ' - (e.prodEuclidean e').sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
                (t₀.externalTensor ℂ τ) (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ)
                (e.prodEuclideanCutoff e' ψ θ')
                (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ
                  (image_tsupport_subset_of_forall_eq_one
                    (fun _ hx ↦ hθθ'.closure θ'.continuous continuous_one hx) hθ'))
                (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
                  hψ hθ')
                ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ))) ξ)
            2 volume ≤
          ENNReal.ofReal (C * ε ^ m) *
            eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) •
              𝓕 ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
                (t₀.externalTensor ℂ τ) Ξ' hΞ' σ) ξ) 2 volume := by
  obtain ⟨C, hC, hest⟩ :=
    Symbol.exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_fstL_le
      EuclideanSpace.finAddLinearIsometryEquivProd hm (a.rTensor G).toSymbol φ.contDiff
      φ.hasCompactSupport ψ.contDiff ψ.hasCompactSupport θ.contDiff θ.hasCompactSupport
      θ'.contDiff θ'.hasCompactSupport hθθ' r
  refine ⟨C, hC, fun χ f ε R hε hR₁ hR κ S s u σ σ' hσ hσ' ↦ ?_⟩
  rw [funext (sectionCutoffPushforwardSchwartz_sub_sectionChartQuantization_conicLift_rTensor he he'
    t₀ t₁ τ hφ hψ (image_tsupport_subset_of_forall_eq_one
      (fun _ hx ↦ hθθ'.closure θ'.continuous continuous_one hx) hθ') hθ' hθθ' hΞ hΞ₁ hΞ' hΞ'₁ a χ f
    hε hR₁ hσ hσ')]
  exact hest χ f hε hR₁ hR _

end ProductChart

section Snd

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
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

include he he'

variable (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
  (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁]

omit [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] in
/-- The slice at `x` of the reading of `∑ₖ sₖ ⊠ uₖ` through `θ' ⊠ ψ`, in the coordinates
`EuclideanSpace.finAddLinearIsometryEquivProd`, is the sum over `k` of `θ'(x)` times the reading
`t(sₖ(e⁻¹ x))` of `sₖ` tensored with the reading of `uₖ` through `ψ`. -/
private theorem withLpSliceRightCLM_sectionCutoffPushforwardSchwartz_sum_tmul
    {ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet)
    {θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
    (hσ : ∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E F₀ p))
    (x : CoordinateSpace n) :
    SchwartzMap.withLpSliceRightCLM ℂ x
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ) (n := n) (n' := n')
          ).symm.toContinuousLinearEquiv
        ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
          (e.prodEuclideanCutoff e' θ' ψ)
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ) σ)) =
      ∑ k ∈ S, (θ' x : ℂ) • (e'.sectionCutoffPushforwardSchwartz he' τ₀ ψ hψ (u k)).postcompCLM
        (ProjectiveTensor.tmulL ℂ V G₀
          (t.continuousLinearMapAt ℂ (e.symm x) (s k (e.symm x)))) := by
  refine SchwartzMap.ext fun y ↦ ?_
  have hΦ : EuclideanSpace.finAddEquivProd
      (((EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ) (n := n) (n' := n')
        ).symm.toContinuousLinearEquiv : _ ≃L[ℝ] _) (toLp 2 (x, y))) = (x, y) := by
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      EuclideanSpace.finAddEquivProd_finAddLinearIsometryEquivProd_symm_toLp]
  rw [SchwartzMap.withLpSliceRightCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, sum_apply, OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply,
    OpenPartialHomeomorph.prodEuclidean_symm_apply, hΦ, hσ]
  by_cases hθψ : θ' x = 0 ∨ ψ y = 0
  · rcases hθψ with h | h <;>
      simp only [h, zero_mul, mul_zero, zero_smul, smul_apply, SchwartzMap.postcompCLM_apply,
        OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply, map_zero, smul_zero,
        Complex.ofReal_zero, zero_apply, Finset.sum_const_zero]
  obtain ⟨hθ'x, hψy⟩ := not_or.1 hθψ
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, SchwartzMap.postcompCLM_apply,
    OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
    Trivialization.continuousLinearMapAt_externalTensor_tmul
    ⟨hθ' ⟨_, subset_tsupport _ hθ'x, rfl⟩, hψ ⟨_, subset_tsupport _ hψy, rfl⟩⟩,
    ProjectiveTensor.tmulL_apply]
  dsimp only
  simp only [← Complex.coe_smul, TensorProduct.tmul_smul, ProjectiveTensor.mk_smul, smul_smul,
    Complex.ofReal_mul]

omit [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] in
/-- The quantization of the uncut lift of `1 ⊗ b` on the reading of `∑ₖ sₖ ⊠ uₖ` through
`θ' ⊠ ψ` is `θ'(x) ∑ₖ t(sₖ(e⁻¹ x)) ⊗ Op(b) vₖ (y)` at `z = (x, y)`, for the readings `vₖ` of the
`uₖ` through `ψ`. -/
private theorem quantizeSchwartzValue_lTensor_comp_sectionCutoffPushforwardSchwartz_sum_tmul
    {ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet)
    {θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet)
    (b : ClassicalSymbol n' G₀ G₁ m)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
    (hσ : ∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E F₀ p))
    (z : CoordinateSpace (n + n')) :
    quantizeSchwartzValue
        ((b.lTensor V).toSymbol.coefficient ∘
          ((sndL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((sndL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap))
        ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
          (e.prodEuclideanCutoff e' θ' ψ)
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ) σ) z =
      (θ' (EuclideanSpace.finAddEquivProd z).1 : ℂ) • ∑ k ∈ S,
        ProjectiveTensor.mk (t.continuousLinearMapAt ℂ (e.symm (EuclideanSpace.finAddEquivProd z).1)
            (s k (e.symm (EuclideanSpace.finAddEquivProd z).1)) ⊗ₜ
          quantizeSchwartzValue b.toSymbol.coefficient
            (e'.sectionCutoffPushforwardSchwartz he' τ₀ ψ hψ (u k))
            (EuclideanSpace.finAddEquivProd z).2) := by
  rw [Symbol.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv,
    EuclideanSpace.snd_finAddLinearIsometryEquivProd,
    EuclideanSpace.fst_finAddLinearIsometryEquivProd,
    withLpSliceRightCLM_sectionCutoffPushforwardSchwartz_sum_tmul he he' t τ₀ hψ hθ' hσ,
    Symbol.quantizeSchwartzValue_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quantizeSchwartzValue_smul_right,
    Symbol.quantizeSchwartzValue_postcompCLM_of_comp_eq b.toSymbol _
      (ProjectiveTensor.tmulL ℂ V G₁ _)
      (fun p ↦ by
        rw [ClassicalSymbol.coefficient_lTensor, ProjectiveTensor.mapL_id_comp_tmulL]),
    ProjectiveTensor.tmulL_apply]

omit [VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))] in
/-- In a product chart, the section `∑ₖ θ sₖ ⊠ Op_{e'}(b) uₖ` is read, at a point `z = (x, y)` of
the target, as `θ(x) φ(y) ∑ₖ t(sₖ(e⁻¹ x)) ⊗ Op(b) vₖ (y)`, for the readings `vₖ` of the `uₖ`
through `ψ`. -/
private theorem sectionCutoffPushforwardSchwartz_sum_tmul_sectionChartQuantization_of_mem
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet) (hθθ' : EqOn θ' 1 (support θ))
    {Ξ : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t.externalTensor ℂ τ₁).baseSet)
    (hΞ₁ : EqOn Ξ 1 (support (e.prodEuclideanCutoff e' θ φ))) (b : ClassicalSymbol n' G₀ G₁ m)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
    {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁, ExternalTensor ℂ E F₁⟯}
    (hσ' : ∀ p, σ' p = ∑ k ∈ S, ((e.cutoffPullback he θ 1 p.1 • s k p.1) ⊗ₜ[ℂ]
      e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b (u k) p.2 : ExternalTensor ℂ E F₁ p))
    {z : CoordinateSpace (n + n')} (hz : z ∈ (e.prodEuclidean e').target) :
    (e.prodEuclidean e').sectionCutoffPushforwardSchwartz
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₁) Ξ hΞ
        σ' z =
      (θ (EuclideanSpace.finAddEquivProd z).1 * φ (EuclideanSpace.finAddEquivProd z).2) •
        ∑ k ∈ S, ProjectiveTensor.mk (t.continuousLinearMapAt ℂ
            (e.symm (EuclideanSpace.finAddEquivProd z).1)
            (s k (e.symm (EuclideanSpace.finAddEquivProd z).1)) ⊗ₜ
          quantizeSchwartzValue b.toSymbol.coefficient
            (e'.sectionCutoffPushforwardSchwartz he' τ₀ ψ hψ (u k))
            (EuclideanSpace.finAddEquivProd z).2) := by
  obtain ⟨hx, hy⟩ : (EuclideanSpace.finAddEquivProd z).1 ∈ e.target ∧
      (EuclideanSpace.finAddEquivProd z).2 ∈ e'.target := by
    simpa using hz
  have hOp := fun k ↦
    OpenPartialHomeomorph.sectionChartQuantization_apply_symm he' _ _ _ _ hφ hψ b (u k) hy
  have hcut : e.cutoffPullback he θ 1 (e.symm (EuclideanSpace.finAddEquivProd z).1) =
      θ (EuclideanSpace.finAddEquivProd z).1 := by
    rw [e.cutoffPullback_one_apply_of_mem he _ (e.map_target hx), e.right_inv hx]
  rw [OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
    OpenPartialHomeomorph.prodEuclidean_symm_apply]
  by_cases hθφ : θ (EuclideanSpace.finAddEquivProd z).1 = 0 ∨
      φ (EuclideanSpace.finAddEquivProd z).2 = 0
  · -- Then `σ'` vanishes at the point, and so does the right side.
    have h0 : σ' (e.symm (EuclideanSpace.finAddEquivProd z).1,
        e'.symm (EuclideanSpace.finAddEquivProd z).2) = 0 := by
      rcases hθφ with h | h
      · simp only [hσ', hcut, h, zero_smul]
        exact Finset.sum_eq_zero fun k _ ↦ ExternalTensor.zero_tmul _
      · simp only [hσ', hOp, h, zero_smul, map_zero]
        exact Finset.sum_eq_zero fun k _ ↦ ExternalTensor.tmul_zero _
    rw [h0, map_zero, smul_zero]
    rcases hθφ with h | h <;> simp only [h, zero_mul, mul_zero, zero_smul]
  obtain ⟨hθx, hφy⟩ := not_or.1 hθφ
  have hb₁ : e.symm (EuclideanSpace.finAddEquivProd z).1 ∈ t.baseSet :=
    hθ' ⟨_, subset_tsupport _ (by rw [Function.mem_support, hθθ' hθx]; exact one_ne_zero), rfl⟩
  have hb₂ : e'.symm (EuclideanSpace.finAddEquivProd z).2 ∈ τ₁.baseSet :=
    hφ ⟨_, subset_tsupport _ hφy, rfl⟩
  have hΞz : Ξ z = 1 := hΞ₁ (by
    rw [Function.mem_support, OpenPartialHomeomorph.prodEuclideanCutoff_apply]
    exact mul_ne_zero hθx hφy)
  rw [hΞz, one_smul, hσ', map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hb₁, hb₂⟩]
  dsimp only
  rw [hOp k, hcut, Trivialization.continuousLinearMapAt_symmL τ₁ hb₂,
    ← Trivialization.coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt ℝ ℂ t, map_smul,
    Trivialization.coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt ℝ ℂ t]
  simp only [← Complex.coe_smul, TensorProduct.smul_tmul_smul, ProjectiveTensor.mk_smul,
    Complex.ofReal_mul]

/-- **The chart term of `1 ⊗ Q` in a product chart.** Let `Op_{e'}(b)` be the chart quantization
of `b` in the chart `e'` of `N` and the frames `τ₀`, `τ₁`, with cutoffs `φ`, `ψ`, and let `θ`, `θ'`
be cutoffs in the chart `e` of `M` with `θ' = 1` on the support of `θ` and `e⁻¹(supp θ')` in the
base set of the frame `t` of `E`. Let `σ = ∑ₖ sₖ ⊠ uₖ` be a finite sum of pure tensors and
`σ' = ∑ₖ θ sₖ ⊠ Op_{e'}(b) uₖ` (with `θ` read on `M` through `e`). Read in the product chart
`c = e.prodEuclidean e'` and the frame `t ⊠ τ₁` through a cutoff `Ξ` equal to `1` on the support of
`θ ⊠ φ`, `σ'` is

`(θ ⊠ φ) · Op((1 ⊗ b) ∘ (P₂ × P₂)) v`,

where `v` is the reading of `σ` in `c` and `t ⊠ τ₀` through `θ' ⊠ ψ`, and `P₂` is the second
coordinate of `ℝⁿ⁺ⁿ' = ℝⁿ × ℝⁿ'`. -/
theorem prodEuclidean_sectionCutoffPushforwardSchwartz_sum_tmul_sectionChartQuantization
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet) (hθθ' : EqOn θ' 1 (support θ))
    {Ξ : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t.externalTensor ℂ τ₁).baseSet)
    (hΞ₁ : EqOn Ξ 1 (support (e.prodEuclideanCutoff e' θ φ))) (b : ClassicalSymbol n' G₀ G₁ m)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
    {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁, ExternalTensor ℂ E F₁⟯}
    (hσ : ∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E F₀ p))
    (hσ' : ∀ p, σ' p = ∑ k ∈ S, ((e.cutoffPullback he θ 1 p.1 • s k p.1) ⊗ₜ[ℂ]
      e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b (u k) p.2 : ExternalTensor ℂ E F₁ p))
    (z : CoordinateSpace (n + n')) :
    (e.prodEuclidean e').sectionCutoffPushforwardSchwartz
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₁) Ξ hΞ
        σ' z =
      e.prodEuclideanCutoff e' θ φ z • quantizeSchwartzValue
        ((b.lTensor V).toSymbol.coefficient ∘
          ((sndL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((sndL 2 ℝ _ _).comp (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap))
        ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
          (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
          (e.prodEuclideanCutoff e' θ' ψ)
          (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
            hθ' hψ) σ) z := by
  -- Off the target of the product chart both cutoffs vanish.
  by_cases hz : z ∈ (e.prodEuclidean e').target
  swap
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦
        hz ((e.prodEuclideanCutoff e' θ φ).tsupport_subset h),
      zero_smul, OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
      image_eq_zero_of_notMem_tsupport fun h ↦ hz (Ξ.tsupport_subset h), zero_smul]
  rw [sectionCutoffPushforwardSchwartz_sum_tmul_sectionChartQuantization_of_mem he he' t τ₀ τ₁ hφ hψ
      hθ' hθθ' hΞ hΞ₁ b hσ' hz,
    quantizeSchwartzValue_lTensor_comp_sectionCutoffPushforwardSchwartz_sum_tmul he he' t τ₀ hψ hθ'
      b hσ z, OpenPartialHomeomorph.prodEuclideanCutoff_apply]
  -- Since `θ θ' = θ`, the factor `θ'` disappears.
  rw [Complex.coe_smul, smul_smul, mul_right_comm, ← Pi.mul_apply ⇑θ ⇑θ', hθθ'.mul_eq_left]

/-- The reading of `σ' - Q_ε σ` through `Ξ` is the error of the Euclidean estimate
`TauCeti.Symbol.exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_sndL_le`
on the reading of `σ` through `Ξ'`. -/
private theorem sectionCutoffPushforwardSchwartz_sub_sectionChartQuantization_conicLift_lTensor
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ : e.symm '' tsupport θ ⊆ t.baseSet) (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet)
    (hθθ' : EqOn θ' 1 (support θ))
    {Ξ : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t.externalTensor ℂ τ₁).baseSet)
    (hΞ₁ : EqOn Ξ 1 (support (e.prodEuclideanCutoff e' θ φ)))
    {Ξ' : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ' : (e.prodEuclidean e').symm '' tsupport Ξ' ⊆ (t.externalTensor ℂ τ₀).baseSet)
    (hΞ'₁ : EqOn Ξ' 1 (support (e.prodEuclideanCutoff e' θ' ψ))) (b : ClassicalSymbol n' G₀ G₁ m)
    (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : 0 < ε)
    (hR₁ : 1 ≤ R)
    {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
    {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁, ExternalTensor ℂ E F₁⟯}
    (hσ : ∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E F₀ p))
    (hσ' : ∀ p, σ' p = ∑ k ∈ S, ((e.cutoffPullback he θ 1 p.1 • s k p.1) ⊗ₜ[ℂ]
      e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b (u k) p.2 : ExternalTensor ℂ E F₁ p))
    (z : CoordinateSpace (n + n')) :
    (e.prodEuclidean e').sectionCutoffPushforwardSchwartz
      (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₁) Ξ hΞ
      (σ' - (e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ)
        ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ) z =
      (θ (EuclideanSpace.finAddLinearIsometryEquivProd z).fst *
        φ (EuclideanSpace.finAddLinearIsometryEquivProd z).snd) •
          quantizeSchwartzValue (b.lTensor V).toSymbol.coefficient
            (SchwartzMap.smulLeftCLM _ ψ (SchwartzMap.withLpSliceRightCLM ℂ
              (EuclideanSpace.finAddLinearIsometryEquivProd z).fst
              (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
                (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                  ).symm.toContinuousLinearEquiv
                ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
                  (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
                  (t.externalTensor ℂ τ₀) Ξ' hΞ' σ))))
            (EuclideanSpace.finAddLinearIsometryEquivProd z).snd -
        (θ (EuclideanSpace.finAddLinearIsometryEquivProd z).fst *
          φ (EuclideanSpace.finAddLinearIsometryEquivProd z).snd) •
          quantizeSchwartzValue ((b.lTensor V).toSymbol.conicLift ((sndL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁).coefficient
            (SchwartzMap.smulLeftCLM _ (fun z ↦
              θ' (EuclideanSpace.finAddLinearIsometryEquivProd z).fst *
                ψ (EuclideanSpace.finAddLinearIsometryEquivProd z).snd)
              ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
                (t.externalTensor ℂ τ₀) Ξ' hΞ' σ)) z := by
  rw [map_sub, sub_apply,
    prodEuclidean_sectionCutoffPushforwardSchwartz_sum_tmul_sectionChartQuantization he he' t τ₀ τ₁
      hφ hψ hθ' hθθ' hΞ hΞ₁ b hσ hσ' z,
    OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_sectionChartQuantization _ _ _ _ _ _ _
      _ hΞ hΞ₁, ClassicalSymbol.toSymbol_conicLift,
    ← OpenPartialHomeomorph.smulLeftCLM_sectionCutoffPushforwardSchwartz _ _ hΞ' _ hΞ'₁ σ,
    coe_prodEuclideanCutoff θ' ψ,
    Symbol.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv_smulLeftCLM_mul
      _ _ θ'.contDiff θ'.hasCompactSupport ψ.contDiff ψ.hasCompactSupport,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply,
    EuclideanSpace.fst_finAddLinearIsometryEquivProd,
    EuclideanSpace.snd_finAddLinearIsometryEquivProd]
  -- Since `θ θ' = θ`, the factor `θ'` disappears.
  rw [Complex.coe_smul, smul_smul, mul_right_comm, ← Pi.mul_apply ⇑θ ⇑θ', hθθ'.mul_eq_left]

/-- **The classical approximation of the chart term of `1 ⊗ Q`.** In the setting of
`TauCeti.prodEuclidean_sectionCutoffPushforwardSchwartz_sum_tmul_sectionChartQuantization`, with `b`
of order `m ≥ 0`, let `Q_ε` be the chart quantization in the product chart and frames, with
cutoffs `θ ⊠ φ` and `θ' ⊠ ψ`, of the lift of `1 ⊗ b` along `P₂` cut off near the axis
`P₂ ζ = 0` (`TauCeti.ClassicalSymbol.conicLift`), a classical operator `Γ(E ⊠ F₀) → Γ(E ⊠ F₁)`.
For every real `r` there is `C` such that, for every finite sum of pure tensors
`σ = ∑ₖ sₖ ⊠ uₖ` and `σ' = ∑ₖ θ sₖ ⊠ Op_{e'}(b) uₖ`,

`‖Ξ · (σ' - Q_ε σ)‖_{H^{r - m}} ≤ C ε ^ m ‖Ξ' · σ‖_{H^r}`,

for the readings in the product chart through `Ξ`, equal to `1` on the support of `θ ⊠ φ`, and
`Ξ'`, equal to `1` on the support of `θ' ⊠ ψ`, uniformly in the conic cutoff, the frequency cutoff,
`ε > 0`, `R ≥ max 1 ε⁻¹` and the finite sum. -/
theorem exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_lTensor_le
    (hm : 0 ≤ m)
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet) (hθθ' : EqOn θ' 1 (support θ))
    {Ξ : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t.externalTensor ℂ τ₁).baseSet)
    (hΞ₁ : EqOn Ξ 1 (support (e.prodEuclideanCutoff e' θ φ)))
    {Ξ' : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    (hΞ' : (e.prodEuclidean e').symm '' tsupport Ξ' ⊆ (t.externalTensor ℂ τ₀).baseSet)
    (hΞ'₁ : EqOn Ξ' 1 (support (e.prodEuclideanCutoff e' θ' ψ)))
    (b : ClassicalSymbol n' G₀ G₁ m) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
        {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯},
        (∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = ∑ k ∈ S, ((e.cutoffPullback he θ 1 p.1 • s k p.1) ⊗ₜ[ℂ]
          e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b (u k) p.2 : ExternalTensor ℂ E F₁ p)) →
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - m) / 2) : ℝ) : ℂ) •
            𝓕 (⇑((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
              (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₁)
              Ξ hΞ (σ' - (e.prodEuclidean e').sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
                (t.externalTensor ℂ τ₀) (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ)
                (e.prodEuclideanCutoff e' θ' ψ)
                (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
                  (image_tsupport_subset_of_forall_eq_one
                    (fun _ hx ↦ hθθ'.closure θ'.continuous continuous_one hx) hθ') hφ)
                (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor
                  hθ' hψ)
                ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ))) ξ)
            2 volume ≤
          ENNReal.ofReal (C * ε ^ m) *
            eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) •
              𝓕 ((e.prodEuclidean e').sectionCutoffPushforwardSchwartz
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
                (t.externalTensor ℂ τ₀) Ξ' hΞ' σ) ξ) 2 volume := by
  obtain ⟨C, hC, hest⟩ :=
    Symbol.exists_eLpNorm_smul_fourier_mul_smul_quantizeSchwartzValue_sub_conicLift_sndL_le
      EuclideanSpace.finAddLinearIsometryEquivProd hm (b.lTensor V).toSymbol θ.contDiff
      θ.hasCompactSupport θ'.contDiff θ'.hasCompactSupport hθθ' φ.contDiff φ.hasCompactSupport
      ψ.contDiff ψ.hasCompactSupport r
  refine ⟨C, hC, fun χ f ε R hε hR₁ hR κ S s u σ σ' hσ hσ' ↦ ?_⟩
  rw [funext (sectionCutoffPushforwardSchwartz_sub_sectionChartQuantization_conicLift_lTensor he he'
    t τ₀ τ₁ hφ hψ (image_tsupport_subset_of_forall_eq_one
      (fun _ hx ↦ hθθ'.closure θ'.continuous continuous_one hx) hθ') hθ' hθθ' hΞ hΞ₁ hΞ' hΞ'₁ b χ f
    hε hR₁ hσ hσ')]
  exact hest χ f hε hR₁ hR _

end Snd

/-! ### Where a product-chart comparison lives -/

section Support

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]

attribute [local instance] prodEuclideanChartedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M × N → Type*} [TopologicalSpace (TotalSpace V E)] [∀ p, AddCommGroup (E p)]
  [∀ p, Module ℝ (E p)] [∀ p, Module ℂ (E p)] [∀ p, TopologicalSpace (E p)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace (n + n'))]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M × N → Type*} [TopologicalSpace (TotalSpace W F)] [∀ p, AddCommGroup (F p)]
  [∀ p, Module ℝ (F p)] [∀ p, Module ℂ (F p)] [∀ p, TopologicalSpace (F p)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace (n + n'))]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}

/-- **A product-chart comparison lives where a larger product cutoff is `1`.** Let `Q` be a chart
quantization in the product chart `e.prodEuclidean e'` with output cutoff `φ₁ ⊠ φ₂`, and let `Ξ₁`,
`Ξ₂` be cutoffs equal to `1` on the supports of `φ₁` and `φ₂`. If a section `σ'` is nonzero only
where the pullbacks of `φ₁` and `φ₂` to `M` and `N` are, then `σ' - Q σ` is nonzero only where the
pullback of `Ξ₁ ⊠ Ξ₂` to `M × N` is `1`. -/
theorem cutoffPullback_prodEuclideanCutoff_eq_one_of_sub_sectionChartQuantization_apply_ne_zero
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {T : Trivialization V (π V E)} [MemTrivializationAtlas T]
    {T' : Trivialization W (π W F)} [MemTrivializationAtlas T']
    {φ₁ Ξ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {φ₂ Ξ₂ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    {Ψ : 𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ)}
    {hφ : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' φ₁ φ₂) ⊆ T'.baseSet}
    {hΨ : (e.prodEuclidean e').symm '' tsupport Ψ ⊆ T.baseSet} {m : ℝ}
    (a : ClassicalSymbol (n + n') V W m) (hΞ₁ : ∀ y ∈ tsupport φ₁, Ξ₁ y = 1)
    (hΞ₂ : ∀ y ∈ tsupport φ₂, Ξ₂ y = 1)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); V, E⟯}
    {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); W, F⟯}
    (hσ' : ∀ p, σ' p ≠ 0 → e.cutoffPullback he φ₁ 1 p.1 ≠ 0 ∧ e'.cutoffPullback he' φ₂ 1 p.2 ≠ 0)
    (p : M × N)
    (hp : (σ' - (e.prodEuclidean e').sectionChartQuantization
      (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') T T'
      (e.prodEuclideanCutoff e' φ₁ φ₂) Ψ hφ hΨ a σ) p ≠ 0) :
    (e.prodEuclidean e').cutoffPullback
      (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
      (e.prodEuclideanCutoff e' Ξ₁ Ξ₂) 1 p = 1 := by
  have h : e.cutoffPullback he φ₁ 1 p.1 ≠ 0 ∧ e'.cutoffPullback he' φ₂ 1 p.2 ≠ 0 := by
    by_cases h : σ' p = 0
    · rw [ContMDiffSection.coe_sub, Pi.sub_apply, h, zero_sub, neg_ne_zero] at hp
      have h₀ :=
        OpenPartialHomeomorph.cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero
          _ _ _ _ _ _ _ _ _ hp
      rw [OpenPartialHomeomorph.cutoffPullback_prodEuclideanCutoff_one_apply he he'] at h₀
      exact ⟨left_ne_zero_of_mul h₀, right_ne_zero_of_mul h₀⟩
    · exact hσ' p h
  exact OpenPartialHomeomorph.cutoffPullback_prodEuclideanCutoff_eq_one he he' hΞ₁ hΞ₂ h.1 h.2

end Support

end TauCeti
