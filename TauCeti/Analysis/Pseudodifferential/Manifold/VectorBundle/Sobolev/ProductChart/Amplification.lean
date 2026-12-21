/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The chart terms of `P ⊗ 1` and `1 ⊗ Q` on the Sobolev spaces of `M × N`

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by
the product charts (`TauCeti.prodEuclideanChartedSpace`), and let `E₀`, `E₁` be smooth complex
bundles over `M` and `F` one over `N`. An operator `P : Γ(E₀) → Γ(E₁)` acts on the pure tensors of
the external tensor product by `s ⊠ u ↦ P s ⊠ u`. When `P = ∑ᵢ Op_{eᵢ}(aᵢ)` is a finite sum of
chart quantizations of classical symbols of order `m ≥ 0`, as every classical operator on a
compact manifold is up to order `-∞` (in the namespace `TauCeti`,
`exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`), this
file shows that this action extends to a continuous linear map

`P ⊗ 1 : H^r(M × N; E₀ ⊠ F) → H^q(M × N; E₁ ⊠ F)`, `q ≤ r - m`,

between the Sobolev spaces of any chart and frame data of `M × N` (in the namespace `TauCeti`,
`exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul`),
and likewise `1 ⊗ Q` for `Q = ∑ᵢ Op_{e'ᵢ}(bᵢ)` on `N`
(`exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_sum_sectionChartQuantization`).
The extension is unique, since sums of pure tensors are dense
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`).

The amplified operator `P ⊗ 1` is not a classical pseudodifferential operator on `M × N`: its
symbol `a(x, ξ)` does not decay in the frequency `η` of the second factor. Its boundedness comes
from its classical approximations instead. On finite sums of pure tensors `σ = ∑ₖ sₖ ⊠ uₖ`, the
section `∑ₖ P sₖ ⊠ uₖ` lies within `C ε ^ m ‖σ‖_{H^r}` of `Q_ε σ`, for a classical operator `Q_ε`
of order `m` on `M × N` built in product charts from the lifts of `aᵢ ⊗ 1` cut off near the axis
of the first factor
(`TauCeti.exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le`),
and `Q_ε` is bounded from `H^r` to `H^{r - m}`. So the action of `P ⊗ 1` on these sums is bounded,
and it extends by density
(`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_norm_sub_le`). Here one
fixed `ε` suffices; the estimate as `ε → 0` is the comparison of `P ⊗ 1` with its classical
approximations.

For `m = r = q = 1` and an elliptic `P` of order `1`, `P ⊗ 1` is the chart part of the entry of
the operator `D_P ⊗ 1 + Γ ⊗ D_Q` of Atiyah and Singer acting from `H¹(M × N)` to `L²(M × N)`, the
operator whose classical approximations `D_ε` are compared with it in the product index theorem.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
-/

public section

noncomputable section

open Bundle Set Function TauCeti WithLp MeasureTheory
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

/-! ### Maps of the factors close to a classical operator -/

section General

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, AddCommGroup (W y)]
  [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)] [∀ y, TopologicalSpace (W y)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n')]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)]
  [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [VectorBundle ℂ F' V']
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  {W' : N → Type*} [TopologicalSpace (TotalSpace G' W')] [∀ y, AddCommGroup (W' y)]
  [∀ y, Module ℝ (W' y)] [∀ y, Module ℂ (W' y)] [∀ y, TopologicalSpace (W' y)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [VectorBundle ℂ G' W']
  [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W')]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W')
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ F G) (π _ (ExternalTensor ℂ V W))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ F G)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ F' G') (π _ (ExternalTensor ℂ V' W'))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ F' G')}

/-- **Maps of the factors close to a classical operator extend to the Sobolev spaces of a
product.** Let `A : Γ(V) → Γ(V')` and `B : Γ(W) → Γ(W')` be linear maps of smooth sections over
compact `M` and `N`, and `Q` a classical pseudodifferential operator of order `m` on `M × N`.
Read the sections of `V ⊠ W` with chart and frame data of `M × N` whose cutoffs add up to `1` and
whose frame cutoffs are `1` over them. If for every finite sum of pure tensors
`σ = ∑ₖ uₖ ⊠ vₖ` the section `σ' = ∑ₖ A uₖ ⊠ B vₖ` satisfies

`‖σ' - Q σ‖_{H^{r - m}(M × N)} ≤ C ‖σ‖_{H^r(M × N)}`,

then for every `q ≤ r - m` there is a continuous linear map
`T : H^r(M × N; V ⊠ W) → H^q(M × N; V' ⊠ W')` sending every pure tensor `u ⊠ v` to `A u ⊠ B v`. -/
theorem exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_norm_sub_le {m r q C : ℝ}
    (A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯)
    (B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G', W'⟯)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ F' G', ExternalTensor ℂ V' W'⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (hq : q ≤ r - m)
    (hC : ∀ (k : ℕ) (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
      (v : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, W⟯)
      (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
      (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ F' G',
        ExternalTensor ℂ V' W'⟯),
      (∀ p, σ p = ∑ i, (u i p.1 ⊗ₜ[ℂ] v i p.2 : ExternalTensor ℂ V W p)) →
      (∀ p, σ' p = ∑ i, (A (u i) p.1 ⊗ₜ[ℂ] B (v i) p.2 : ExternalTensor ℂ V' W' p)) →
      ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' - Q σ)‖ ≤
        C * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖) :
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ F' G',
          ExternalTensor ℂ V' W'⟯)
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, W⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) →
        (∀ p, σ' p = (A u p.1 ⊗ₜ[ℂ] B v p.2 : ExternalTensor ℂ V' W' p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ' := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  -- `Q` is bounded from `H^r` to `H^q`, so the action of `A ⊗ B` on finite sums of pure tensors is.
  obtain ⟨C', hC'⟩ := exists_norm_sectionChartReading_apply_le (he := hc₀) (t := T₀) (hρ := hρ₀)
    (b := b₀) (he' := hc₁) (φ := ψ₁) (t' := T₁) (hχ := hρ₁) (b' := b₁) hQ hψ₀ hρψ₀ hq
  obtain ⟨T, -, hT⟩ := exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul (K := C + C')
    A B fun k u v σ σ' hσ hσ' ↦ by
      calc ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ'‖
          ≤ ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q (σ' - Q σ)‖ +
              ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q (Q σ)‖ := by
            rw [map_sub]
            exact norm_le_norm_sub_add _ _
        _ ≤ C * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ +
              C' * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ :=
            add_le_add ((norm_sectionChartReading_le_of_le hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ hq _).trans
              (hC k u v σ σ' hσ hσ')) (hC' σ)
        _ = (C + C') * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := (add_mul _ _ _).symm
  exact ⟨T, hT⟩

end General

/-! ### The chart terms of `P ⊗ 1` -/

section Fst

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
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
  [ContMDiffVectorBundle ∞ G F 𝓘(ℝ, CoordinateSpace n')]
  {m : ℝ}
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V₀ G) (π _ (ExternalTensor ℂ E₀ F))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V₀ G)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G) (π _ (ExternalTensor ℂ E₁ F))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G)}

/-- **The chart terms of `P ⊗ 1` act on the Sobolev spaces of `M × N`.** Let
`P = ∑ᵢ Op_{eᵢ}(aᵢ)` be a finite sum of chart quantizations of classical symbols `aᵢ` of order
`m ≥ 0` in charts `eᵢ` of the compact manifold `M` and frames `t₀ᵢ`, `t₁ᵢ` of `E₀`, `E₁`, where the
sources of the charts lie in the base sets of the frames. Read the sections of `E₀ ⊠ F` and of
`E₁ ⊠ F` over `M × N`, for a compact `N`, with any chart and frame data of `M × N`, those of
`E₀ ⊠ F` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them. Then for every
`q ≤ r - m` there is a continuous linear map

`P ⊗ 1 : H^r(M × N; E₀ ⊠ F) → H^q(M × N; E₁ ⊠ F)`

sending every pure tensor `s ⊠ u` to `P s ⊠ u`. It is unique
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). -/
theorem exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul
    (hm : 0 ≤ m) {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hq : q ≤ r - m) :
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = ((∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) s p.1 ⊗ₜ[ℂ]
          u p.2 : ExternalTensor ℂ E₁ F p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ' := by
  -- Charts `e' y` of `N` over which `F` is trivial, with cutoffs `θ y` whose pullbacks add up to
  -- `1` over the finitely many `y ∈ S`, and cutoffs `θ' y` equal to `1` on their supports.
  choose e' he' hy hτ _ using fun y : N ↦
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n') ∞ G F G F y
  obtain ⟨S, θ, hθ⟩ := exists_sum_complexCutoffPullback_eq_one e' he' hy
  obtain ⟨θ', hθ'⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) θ
  have hθ1 (y : N) : ∑ j : S, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1 := by
    have h := congrArg (fun g ↦ g y) hθ
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply, ContMDiffMap.coe_one,
      Pi.one_apply] at h
    rw [Finset.sum_coe_sort S fun j ↦ (e' j).cutoffPullback (he' j) (θ j) 1 y]
    exact_mod_cast h
  -- The chart estimates for one fixed `ε = R = 1`, against a classical operator of order `m`.
  obtain ⟨C, -, hC⟩ :=
    exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm he hE₀ hE₁ φ ψ a
      (e' := fun j : S ↦ e' j) (fun j ↦ he' j) (τ := fun j : S ↦ trivializationAt G F j)
      (fun j ↦ hτ j) (θ := fun j ↦ θ j) (θ' := fun j ↦ θ' j) hθ1
      (fun j _ hz ↦ hθ' j _ (subset_tsupport _ hz)) hψ₀ hρψ₀ r
  exact exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_norm_sub_le _
    LinearMap.id (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        _ _ _ _ _ _ _ _) hψ₀ hρψ₀ hq fun k u v σ σ' hσ hσ' ↦ by
    simpa using hC default default one_pos le_rfl (by norm_num) (S := Finset.univ) hσ
      (by simpa using hσ')

end Fst

/-! ### The chart terms of `1 ⊗ Q` -/

section Snd

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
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
  [VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V G₀) (π _ (ExternalTensor ℂ E F₀))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V G₀)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V G₁) (π _ (ExternalTensor ℂ E F₁))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V G₁)}

/-- **The chart terms of `1 ⊗ Q` act on the Sobolev spaces of `M × N`.** Let
`Q = ∑ᵢ Op_{e'ᵢ}(bᵢ)` be a finite sum of chart quantizations of classical symbols `bᵢ` of order
`m ≥ 0` in charts `e'ᵢ` of the compact manifold `N` and frames `τ₀ᵢ`, `τ₁ᵢ` of `F₀`, `F₁`, where
the sources of the charts lie in the base sets of the frames. Read the sections of `E ⊠ F₀` and of
`E ⊠ F₁` over `M × N`, for a compact `M`, with any chart and frame data of `M × N`, those of
`E ⊠ F₀` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them. Then for every
`q ≤ r - m` there is a continuous linear map

`1 ⊗ Q : H^r(M × N; E ⊠ F₀) → H^q(M × N; E ⊠ F₁)`

sending every pure tensor `s ⊠ u` to `s ⊠ Q u`. It is unique
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). -/
theorem exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_sum_sectionChartQuantization
    (hm : 0 ≤ m) {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hq : q ≤ r - m) :
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i)
          (φ i) (ψ i) (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
          (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i)) u p.2 :
          ExternalTensor ℂ E F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ' := by
  -- Charts `e x` of `M` over which `E` is trivial, with cutoffs `θ x` whose pullbacks add up to `1`
  -- over the finitely many `x ∈ S`, and cutoffs `θ' x` equal to `1` on their supports.
  choose e he hx hE _ using fun x : M ↦
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E V E x
  obtain ⟨S, θ, hθ⟩ := exists_sum_complexCutoffPullback_eq_one e he hx
  obtain ⟨θ', hθ'⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) θ
  have hθ1 (x : M) : ∑ j : S, (e j).cutoffPullback (he j) (θ j) 1 x = 1 := by
    have h := congrArg (fun g ↦ g x) hθ
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply, ContMDiffMap.coe_one,
      Pi.one_apply] at h
    rw [Finset.sum_coe_sort S fun j ↦ (e j).cutoffPullback (he j) (θ j) 1 x]
    exact_mod_cast h
  -- The chart estimates for one fixed `ε = R = 1`, against a classical operator of order `m`.
  obtain ⟨C, -, hC⟩ :=
    exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm he' hτ₀ hτ₁ φ ψ b
      (e := fun j : S ↦ e j) (fun j ↦ he j) (t := fun j : S ↦ trivializationAt V E j)
      (fun j ↦ hE j) (θ := fun j ↦ θ j) (θ' := fun j ↦ θ' j) hθ1
      (fun j _ hz ↦ hθ' j _ (subset_tsupport _ hz)) hψ₀ hρψ₀ r
  exact exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_norm_sub_le LinearMap.id
    _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        _ _ _ _ _ _ _ _) hψ₀ hρψ₀ hq fun k u v σ σ' hσ hσ' ↦ by
    simpa using hC default default one_pos le_rfl (by norm_num) (S := Finset.univ) hσ
      (by simpa using hσ')

end Snd

end TauCeti
