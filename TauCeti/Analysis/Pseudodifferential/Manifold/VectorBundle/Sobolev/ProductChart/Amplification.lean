/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.ContMDiff
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Lp
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization
import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor.Norm
import TauCeti.Analysis.InnerProductSpace.TensorProduct
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex

/-!
# The amplifications `P ⊗ 1` and `1 ⊗ Q` on the Sobolev spaces of `M × N`

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by
the product charts (`TauCeti.prodEuclideanChartedSpace`), and let `E₀`, `E₁` be smooth complex
bundles over `M` and `F` one over `N`. An operator `P : Γ(E₀) → Γ(E₁)` acts on the pure tensors of
the external tensor product by `s ⊠ u ↦ P s ⊠ u`. When `P = ∑ᵢ Op_{eᵢ}(aᵢ)` is a finite sum of
chart quantizations of classical symbols of order `m ≥ 0`, as every classical operator on a
compact manifold is up to order `-∞` (in the namespace `TauCeti`,
`exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`), this
file shows that this action extends to a continuous linear map

`P ⊗ 1 : H^r(M × N; E₀ ⊠ F) → H^q(M × N; E₁ ⊠ F)`, `q ≤ r - m`,

between the Sobolev spaces of any chart and frame data of `M × N`, those of `E₀ ⊠ F` with cutoffs
adding up to `1` and frame cutoffs equal to `1` over them (in the namespace `TauCeti`,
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

**Operators of order `0`.** The chart sums leave the remainder `P - ∑ᵢ Op_{eᵢ}(aᵢ)`, of order
`-∞`. A tensor product `A ⊗ B` of classical operators of order `0` on `M` and on `N`, such as this
remainder and the identity, extends to a continuous linear map

`A ⊗ B : H^r(M × N; V ⊠ W) → H^q(M × N; V' ⊠ W')`, `q ≤ 0 ≤ r`

(`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero`). Read in
product chart data, the chart norm of order `0` of a finite sum `∑ₖ uₖ ⊠ vₖ` is the norm of
`∑ₖ uₖ ⊗ vₖ` in the tensor product of the readings of order `0` of the factors
(`TauCeti.norm_sectionChartReading_zero_of_forall_apply_eq_tmul`), and the bounds of `A` and `B`
in these readings pass to such sums (`TauCeti.norm_sectionChartReading_zero_le_of_norm_le`). The
orders `r` and `q` are compared with `0` through the identity of `M × N`, which is why
`q ≤ 0 ≤ r`: chart data of `M × N` with cutoffs adding up to `1` dominate product data at every
lower order, and product data with cutoffs adding up to `1` dominate any chart data at every lower
order (`TauCeti.exists_norm_sectionChartReading_prodEuclidean_le`,
`TauCeti.exists_norm_sectionChartReading_le_prodEuclidean`).

**Classical operators.** Adding the two, every classical pseudodifferential operator `P` of order
`m ≥ 0` on `M` gives a continuous linear map

`P ⊗ 1 : H^r(M × N; E₀ ⊠ F) → H^q(M × N; E₁ ⊠ F)`, `0 ≤ r`, `q ≤ min 0 (r - m)`,

sending `s ⊠ u` to `P s ⊠ u`
(`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_apply_tmul`), and likewise
`1 ⊗ Q` for `Q` on `N`
(`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_apply`). For `m = r = 1`
and `q = 0` these are maps from `H¹(M × N)` to `H⁰(M × N)`. When the target chart data also have
cutoffs adding up to `1` and frame cutoffs equal to `1` over them, `H⁰(M × N)` is `L²(M × N)` up
to equivalent norms (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`).

**Classical operators into `L²`.** A classical operator `P` of order `m ≥ 0` is the sum of its
chart terms and of an operator `S` of order `-∞`, which need not be a sum of chart terms. For
Hermitian bundles and finite measures `μ` on `M` and `ν` on `N` with smooth positive densities,
`S` is bounded from `L²(E₀, μ)` to `L²(E₁, μ)` (`TauCeti.sectionLpExtension`), so its amplification
`S ⊗ 1` is bounded from `L²(E₀, μ) ⊗̂ L²(F, ν)` to `L²(E₁, μ) ⊗̂ L²(F, ν)`, which are
`L²(E₀ ⊠ F, μ ⊗ ν)` and `L²(E₁ ⊠ F, μ ⊗ ν)` (`TauCeti.LpSection.completedTensorProdEquiv`).
Adding the chart terms, read in `H⁰(M × N) = L²(M × N)`, gives for every `r ≥ m` a continuous
linear map

`P ⊗ 1 : H^r(M × N; E₀ ⊠ F) → L²(E₁ ⊠ F, μ ⊗ ν)`

sending `s ⊠ u` to the class of `P s ⊠ u` (`TauCeti.exists_continuousLinearMap_toLp_eq_apply_tmul`),
and likewise `1 ⊗ Q` for a classical operator `Q` on `N`
(`TauCeti.exists_continuousLinearMap_toLp_eq_tmul_apply`).

For `m = r = 1` and elliptic `P` and `Q` of order `1`, these are the operators by which the entries
`P ⊗ 1`, `-(1 ⊗ Q†)`, `1 ⊗ Q` and `P† ⊗ 1` of the even-to-odd part of the operator
`D_P ⊗ 1 + Γ ⊗ D_Q` of Atiyah and Singer act on pure tensors of smooth sections, from `H¹(M × N)`
to `L²(M × N)`. It is this operator whose classical approximations `D_ε` are compared with it in the
product index theorem.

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

/-! ### Comparison of chart data of `M × N` with product data -/

section ProductData

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, AddCommGroup (W y)]
  [∀ y, Module ℂ (W y)] [∀ y, TopologicalSpace (W y)] [FiberBundle G W] [VectorBundle ℂ G W]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)]
  [∀ x, Module ℂ (V' x)] [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  {W' : N → Type*} [TopologicalSpace (TotalSpace G' W')] [∀ y, AddCommGroup (W' y)]
  [∀ y, Module ℂ (W' y)] [∀ y, TopologicalSpace (W' y)] [FiberBundle G' W']
  [VectorBundle ℂ G' W']

attribute [local instance] prodEuclideanChartedSpace

variable [∀ p, Module ℝ (ExternalTensor ℂ V W p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [∀ p, Module ℝ (ExternalTensor ℂ V' W' p)]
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

variable (hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀) in
/-- **Product chart data are dominated by chart data of `M × N`.** Read the sections of `V ⊠ W`
over `M × N` with chart data whose cutoffs add up to `1` and frame cutoffs equal to `1` over them.
For `p ≤ r`, the chart norm of order `p` in the product data built from any chart data of `V` and
`W` is bounded by a constant times the chart norm of order `r` in the given data. -/
theorem exists_norm_sectionChartReading_prodEuclidean_le
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {p r : ℝ} (hpr : p ≤ r)
    {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (t : ι → Trivialization F (π F V))
    [∀ i, MemTrivializationAtlas (t i)] (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ F)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ι' → Trivialization G (π G W))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n'), N; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis κ' ℂ G) :
    ∃ C, ∀ σ, ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') p σ‖ ≤
      C * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_apply_le (t := T₀) (hρ := hρ₀) (b := b₀)
    (he' := fun ij : ι × ι' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
    (φ := fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
    (t' := fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
    (χ := fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
    (hχ := fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ ij.1) (hχ ij.2)) (b' := ProjectiveTensor.basis b b')
    id_mem_sectionClassicalPseudodifferentialOperators hψ₀ hρψ₀ (q := p) (s := r) (by linarith)
  exact ⟨C, hC⟩

variable (hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁) in
/-- **Chart data of `M × N` are dominated by product chart data.** Read the sections of `V' ⊠ W'`
over `M × N` with the product data built from chart data of `V'` and `W'` whose cutoffs add up to
`1` and frame cutoffs equal to `1` over them. For `q ≤ p`, the chart norm of order `q` in any chart
data of `M × N` is bounded by a constant times the chart norm of order `p` in the product data. -/
theorem exists_norm_sectionChartReading_le_prodEuclidean
    {ι₂ ι₂' κ₂ κ₂' : Type*} [Fintype ι₂] [Fintype ι₂'] [Fintype κ₂] [Fintype κ₂']
    {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)) (t₂ : ι₂ → Trivialization F' (π F' V'))
    [∀ i, MemTrivializationAtlas (t₂ i)] (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet) (b₂ : Module.Basis κ₂ ℂ F')
    {e₂' : ι₂' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ))
    (t₂' : ι₂' → Trivialization G' (π G' W')) [∀ j, MemTrivializationAtlas (t₂' j)]
    (χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n'), N; ℝ⟯)
    (hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet) (b₂' : Module.Basis κ₂' ℂ G')
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ z ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm z) = 1)
    (hφ₂ : ∀ y, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 y = 1)
    (hχφ₂ : ∀ j, ∀ z ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm z) = 1) {p q : ℝ} (hqp : q ≤ p) :
    ∃ C, ∀ τ, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q τ‖ ≤ C * ‖sectionChartReading
      (fun ij : ι₂ × ι₂' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he₂ ij.1) (he₂' ij.2))
      (fun ij ↦ (e₂ ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ₂ ij.1) (φ₂ ij.2))
      (fun ij ↦ (t₂ ij.1).externalTensor ℂ (t₂' ij.2))
      (fun ij ↦ (ρ₂ ij.1).prodEuclideanMul (χ₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ₂ ij.1) (hχ₂ ij.2)) (ProjectiveTensor.basis b₂ b₂') p τ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_apply_le (he' := hc₁) (φ := ψ₁) (t' := T₁)
    (χ := ρ₁) (hχ := hρ₁) (b' := b₁)
    (he := fun ij : ι₂ × ι₂' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he₂ ij.1) (he₂' ij.2))
    (ψ := fun ij ↦ (e₂ ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ₂ ij.1) (φ₂ ij.2))
    (t := fun ij ↦ (t₂ ij.1).externalTensor ℂ (t₂' ij.2))
    (ρ := fun ij ↦ (ρ₂ ij.1).prodEuclideanMul (χ₂ ij.2))
    (hρ := fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ₂ ij.1) (hχ₂ ij.2)) (b := ProjectiveTensor.basis b₂ b₂')
    id_mem_sectionClassicalPseudodifferentialOperators
    (OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply he₂ he₂' hψ₂ hφ₂)
    (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ₂ ij.1) (hχφ₂ ij.2))
    (q := q) (s := p) (by linarith)
  exact ⟨C, hC⟩

end ProductData

/-! ### Tensor products of operators of order `0` -/

section OrderZero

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
  [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, CoordinateSpace n)]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  {W' : N → Type*} [TopologicalSpace (TotalSpace G' W')] [∀ y, AddCommGroup (W' y)]
  [∀ y, Module ℝ (W' y)] [∀ y, Module ℂ (W' y)] [∀ y, TopologicalSpace (W' y)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [VectorBundle ℂ G' W']
  [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, CoordinateSpace n')]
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

omit [CompactSpace M] [CompactSpace N] in
/-- The estimate behind
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero`,
for given chart data of the four bundles over the factors, each with cutoffs adding up to `1`:
the operators `A` and `B` of order `0` are bounded in the readings of order `0` of the factors,
and the orders `r ≥ 0` and `q ≤ 0` on `M × N` are compared with the order `0` of the product data
through the identity of `M × N`. -/
private theorem exists_norm_sectionChartReading_le_of_mem_zero
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯}
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G', W'⟯}
    (hA : A ∈ sectionClassicalPseudodifferentialOperators 0)
    (hB : B ∈ sectionClassicalPseudodifferentialOperators 0)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 0 ≤ r)
    (hq : q ≤ 0) {ι ι' ι₂ ι₂' : Type*} [Fintype ι] [Fintype ι'] [Fintype ι₂] [Fintype ι₂']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization F (π F V)}
    [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ z ∈ tsupport (ψ i), ρ i ((e i).symm z) = 1)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N}
    {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization G (π G W)}
    [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n'), N; ℝ⟯}
    {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
    (hφ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 y = 1)
    (hχφ : ∀ j, ∀ z ∈ tsupport (φ j), χ j ((e' j).symm z) = 1)
    {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : ι₂ → Trivialization F' (π F' V')}
    [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet}
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ z ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm z) = 1)
    {e₂' : ι₂' → OpenPartialHomeomorph N (CoordinateSpace n')}
    {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N}
    {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
    {t₂' : ι₂' → Trivialization G' (π G' W')} [∀ j, MemTrivializationAtlas (t₂' j)]
    {χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n'), N; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet}
    (hφ₂ : ∀ y, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 y = 1)
    (hχφ₂ : ∀ j, ∀ z ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm z) = 1) :
    ∃ K, ∀ (k : ℕ) (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
      (v : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, W⟯)
      (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
      (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ F' G',
        ExternalTensor ℂ V' W'⟯),
      (∀ p, σ p = ∑ i, (u i p.1 ⊗ₜ[ℂ] v i p.2 : ExternalTensor ℂ V W p)) →
      (∀ p, σ' p = ∑ i, (A (u i) p.1 ⊗ₜ[ℂ] B (v i) p.2 : ExternalTensor ℂ V' W' p)) →
      ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ'‖ ≤
        K * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  -- Bases of the model fibres.
  set b := Module.finBasis ℂ F
  set b' := Module.finBasis ℂ G
  set b₂ := Module.finBasis ℂ F'
  set b₂' := Module.finBasis ℂ G'
  -- `A` and `B` are bounded in the readings of order `0` of the factors.
  obtain ⟨KA, hKA⟩ := exists_norm_sectionChartReading_apply_le (hρ := hρ) (b := b) (he' := he₂)
    (φ := ψ₂) (hχ := hρ₂) (b' := b₂) hA hψ hρψ (q := 0) (s := 0) (by norm_num)
  obtain ⟨KB, hKB⟩ := exists_norm_sectionChartReading_apply_le (hρ := hχ) (b := b') (he' := he₂')
    (φ := φ₂) (hχ := hχ₂) (b' := b₂') hB hφ hχφ (q := 0) (s := 0) (by norm_num)
  -- The chart norm of order `0` in the product data of `V ⊠ W` is bounded by that of order `r` in
  -- the given data, and the chart norm of order `q` in the given data of `V' ⊠ W'` by that of
  -- order `0` in its product data, which have cutoffs adding up to `1`.
  obtain ⟨C₀, hC₀⟩ := exists_norm_sectionChartReading_prodEuclidean_le hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hψ₀
    hρψ₀ hr he ψ t ρ hρ b he' φ t' χ hχ b'
  obtain ⟨C₁, hC₁⟩ := exists_norm_sectionChartReading_le_prodEuclidean hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ he₂ ψ₂
    t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hψ₂ hρψ₂ hφ₂ hχφ₂ hq
  -- Make the constants nonnegative.
  have hle {C : ℝ} {x y : ℝ} (hxy : x ≤ C * y) (hy : 0 ≤ y) : x ≤ max C 0 * y :=
    hxy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy)
  refine ⟨max C₁ 0 * (max KA 0 * (max KB 0 * max C₀ 0)), fun k u v σ σ' hσ hσ' ↦ ?_⟩
  calc ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ'‖
      ≤ max C₁ 0 * ‖sectionChartReading _ _ _ _ _ (ProjectiveTensor.basis b₂ b₂') 0 σ'‖ :=
        hle (hC₁ σ') (norm_nonneg _)
    _ ≤ max C₁ 0 * (max KA 0 * (max KB 0 *
          ‖sectionChartReading _ _ _ _ _ (ProjectiveTensor.basis b b') 0 σ‖)) := by
        gcongr
        exact norm_sectionChartReading_zero_le_of_norm_le he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂
          ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' (le_max_right _ _) (fun w ↦ hle (hKA w) (norm_nonneg _))
          (fun w ↦ hle (hKB w) (norm_nonneg _)) u v hσ hσ'
    _ ≤ max C₁ 0 * (max KA 0 * (max KB 0 *
          (max C₀ 0 * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖))) := by
        gcongr
        exact hle (hC₀ σ) (norm_nonneg _)
    _ = _ := by ring

/-- **Tensor products of operators of order `0` act on the Sobolev spaces of `M × N`.** Let
`A : Γ(V) → Γ(V')` and `B : Γ(W) → Γ(W')` be classical pseudodifferential operators of order `0`
on compact `M` and `N`, for instance operators of order `-∞` or the identity. Read the sections of
`V ⊠ W` and of `V' ⊠ W'` over `M × N` with any chart and frame data of `M × N`, those of `V ⊠ W`
with cutoffs adding up to `1` and frame cutoffs equal to `1` over them. Then for `r ≥ 0` and
`q ≤ 0` there is a continuous linear map

`A ⊗ B : H^r(M × N; V ⊠ W) → H^q(M × N; V' ⊠ W')`

sending every pure tensor `u ⊠ v` to `A u ⊠ B v`. It is unique
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). -/
theorem exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero
    (A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯)
    (B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G', W'⟯)
    (hA : A ∈ sectionClassicalPseudodifferentialOperators 0)
    (hB : B ∈ sectionClassicalPseudodifferentialOperators 0)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 0 ≤ r)
    (hq : q ≤ 0) :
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
  -- Chart and frame data of the four bundles over the factors, with cutoffs adding up to `1`.
  obtain ⟨_, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := F) (V := V)
  obtain ⟨_, c', φ, χ, hφ, hχ, hχφ⟩ := exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff
    (EM := CoordinateSpace n') (F := G) (V := W)
  obtain ⟨_, c₂, ψ₂, ρ₂, hψ₂, hρ₂, hρψ₂⟩ := exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff
    (EM := CoordinateSpace n) (F := F') (V := V')
  obtain ⟨_, c₂', φ₂, χ₂, hφ₂, hχ₂, hχφ₂⟩ := exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff
    (EM := CoordinateSpace n') (F := G') (V := W')
  obtain ⟨K, hK⟩ := exists_norm_sectionChartReading_le_of_mem_zero (T₀ := T₀) (hρ₀ := hρ₀)
    (b₀ := b₀) (T₁ := T₁) (hρ₁ := hρ₁) (b₁ := b₁) (t := fun i ↦ trivializationAt F V (c i))
    (hρ := hρ) (t' := fun j ↦ trivializationAt G W (c' j)) (hχ := hχ)
    (t₂ := fun i ↦ trivializationAt F' V' (c₂ i)) (hρ₂ := hρ₂)
    (t₂' := fun j ↦ trivializationAt G' W' (c₂' j)) (hχ₂ := hχ₂) hA hB hψ₀ hρψ₀ hr hq hψ hρψ hφ
    hχφ hψ₂ hρψ₂ hφ₂ hχφ₂
  obtain ⟨T, -, hT⟩ := exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul A B hK
  exact ⟨T, hT⟩

end OrderZero

/-! ### The operator `P ⊗ 1` -/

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
  -- Charts `e' j` of `N` over which `F` is trivial, with cutoffs `θ j` whose pullbacks add up to
  -- `1`, and cutoffs `θ' j` equal to `1` on their supports.
  obtain ⟨N', e', he', c, θ, θ', hτ, hθ, hθθ'⟩ :=
    exists_sum_cutoffPullback_eq_one_and_source_subset_baseSet
      (EM := CoordinateSpace n') G F
  -- The chart estimates for one fixed `ε = R = 1`, against a classical operator of order `m`.
  obtain ⟨C, -, hC⟩ :=
    exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm he hE₀ hE₁ φ ψ a he'
      (τ := fun j ↦ trivializationAt G F (c j)) hτ hθ hθθ' hψ₀ hρψ₀ r
  -- The classical operator `Q₁` of order `m` on `M × N`, the sum of the chart quantizations in the
  -- product charts of the lifts of `aᵢ ⊗ 1` cut off near the axis of the first factor.
  set Q := ∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
    (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
    ((t₀ i).externalTensor ℂ (trivializationAt G F (c j)))
    ((t₁ i).externalTensor ℂ (trivializationAt G F (c j)))
    ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j)) ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
    ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
      (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hτ j)))
    ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
      (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hτ j)))
    (((a i).rTensor G).conicLift ((fstL 2 ℝ _ _).comp
      (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
        ).toContinuousLinearEquiv.toContinuousLinearMap) default default one_pos.ne' le_rfl)
  exact exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_norm_sub_le _
    LinearMap.id (Q := Q) (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        ..) hψ₀ hρψ₀ hq fun k u v σ σ' hσ hσ' ↦ by
    simpa only [Q, LinearMap.sum_apply, Real.one_rpow, mul_one] using
      hC (χ := default) (f := default) one_pos le_rfl (by norm_num) (S := Finset.univ) hσ
        (by simpa only [LinearMap.id_apply] using hσ')

/-- **`P ⊗ 1` acts on the Sobolev spaces of `M × N`.** Let `P : Γ(E₀) → Γ(E₁)` be a classical
pseudodifferential operator of order `m ≥ 0` on the compact manifold `M`. Read the sections of
`E₀ ⊠ F` and of `E₁ ⊠ F` over `M × N`, for a compact `N`, with any chart and frame data of `M × N`,
those of `E₀ ⊠ F` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them. Then for
`r ≥ 0` and `q ≤ min 0 (r - m)` there is a continuous linear map

`P ⊗ 1 : H^r(M × N; E₀ ⊠ F) → H^q(M × N; E₁ ⊠ F)`

sending every pure tensor `s ⊠ u` to `P s ⊠ u`. It is unique
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). -/
theorem exists_continuousLinearMap_toSectionChartSobolevSpace_eq_apply_tmul (hm : 0 ≤ m)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 0 ≤ r)
    (hqr : q ≤ r - m) (hq : q ≤ 0) :
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ' := by
  -- `P` is a finite sum `Q` of chart quantizations up to an operator `P - Q` of order `-∞`.
  obtain ⟨S, e, he, hE₀, hE₁, φ, ψ, _, -, -, -, hdec, -⟩ :=
    exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
      (n := n) (M := M) (V := V₀) (E := E₀) (W := V₁) (F := E₁)
  obtain ⟨a, hS, -⟩ := hdec m P hP
  set Q := ∑ x ∈ S, (e x).sectionChartQuantization (he x) (trivializationAt V₀ E₀ x)
    (trivializationAt V₁ E₁ x) (φ x) (ψ x)
    (((e x).symm_image_tsupport_subset_source (φ x)).trans (hE₁ x))
    (((e x).symm_image_tsupport_subset_source (ψ x)).trans (hE₀ x)) (a x)
  -- `Q ⊗ 1` by the chart estimates, and `(P - Q) ⊗ 1` as a tensor product of operators of order
  -- `0`.
  obtain ⟨TQ, hTQ⟩ :=
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
      (b₁ := b₁) hm
      (ι := S) (fun x ↦ he x) (t₀ := fun x ↦ trivializationAt V₀ E₀ x)
      (t₁ := fun x ↦ trivializationAt V₁ E₁ x) (fun x ↦ hE₀ x) (fun x ↦ hE₁ x) (fun x ↦ φ x)
      (fun x ↦ ψ x) (fun x ↦ a x) hψ₀ hρψ₀ hqr
  obtain ⟨TS, hTS⟩ :=
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
      (b₁ := b₁) (P - Q) LinearMap.id
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
        hS) id_mem_sectionClassicalPseudodifferentialOperators hψ₀ hρψ₀ hr hq
  refine ⟨TQ + TS, fun σ σ' s u hσ hσ' ↦ ?_⟩
  rw [add_apply,
    hTQ σ (((Q s).externalTensorComplex u).prodEuclideanChartedSpace) s u hσ fun p ↦ by
      simp [Q, ← Finset.sum_coe_sort S],
    hTS σ ((((P - Q) s).externalTensorComplex u).prodEuclideanChartedSpace) s u hσ fun p ↦ by
      simp, ← map_add]
  congr 1
  ext p
  simp only [hσ', ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply]
  rw [← ExternalTensor.add_tmul]
  rw [LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply]
  exact congrArg (· ⊗ₜ[ℂ] u p.2) (add_sub_cancel _ _)

end Fst

/-! ### The operator `1 ⊗ Q` -/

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
  -- Charts `e j` of `M` over which `E` is trivial, with cutoffs `θ j` whose pullbacks add up to
  -- `1`, and cutoffs `θ' j` equal to `1` on their supports.
  obtain ⟨N', e, he, c, θ, θ', hE, hθ, hθθ'⟩ :=
    exists_sum_cutoffPullback_eq_one_and_source_subset_baseSet
      (EM := CoordinateSpace n) V E
  -- The chart estimates for one fixed `ε = R = 1`, against a classical operator of order `m`.
  obtain ⟨C, -, hC⟩ :=
    exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm he' hτ₀ hτ₁ φ ψ b he
      (t := fun j ↦ trivializationAt V E (c j)) hE hθ hθθ' hψ₀ hρψ₀ r
  -- The classical operator `Q₁` of order `m` on `M × N`, the sum of the chart quantizations in the
  -- product charts of the lifts of `1 ⊗ bᵢ` cut off near the axis of the second factor.
  set Q := ∑ i, ∑ j, ((e j).prodEuclidean (e' i)).sectionChartQuantization
    (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
    ((trivializationAt V E (c j)).externalTensor ℂ (τ₀ i))
    ((trivializationAt V E (c j)).externalTensor ℂ (τ₁ i))
    ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i)) ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
    ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
      (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₁ i)))
    ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
      (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₀ i)))
    (((b i).lTensor V).conicLift ((sndL 2 ℝ _ _).comp
      (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
        ).toContinuousLinearEquiv.toContinuousLinearMap) default default one_pos.ne' le_rfl)
  exact exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_norm_sub_le LinearMap.id
    _ (Q := Q) (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        ..) hψ₀ hρψ₀ hq fun k u v σ σ' hσ hσ' ↦ by
    simpa only [Q, LinearMap.sum_apply, Real.one_rpow, mul_one] using
      hC (χ := default) (f := default) one_pos le_rfl (by norm_num) (S := Finset.univ) hσ
        (by simpa only [LinearMap.id_apply] using hσ')

/-- **`1 ⊗ Q` acts on the Sobolev spaces of `M × N`.** Let `Q : Γ(F₀) → Γ(F₁)` be a classical
pseudodifferential operator of order `m ≥ 0` on the compact manifold `N`. Read the sections of
`E ⊠ F₀` and of `E ⊠ F₁` over `M × N`, for a compact `M`, with any chart and frame data of `M × N`,
those of `E ⊠ F₀` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them. Then for
`r ≥ 0` and `q ≤ min 0 (r - m)` there is a continuous linear map

`1 ⊗ Q : H^r(M × N; E ⊠ F₀) → H^q(M × N; E ⊠ F₁)`

sending every pure tensor `s ⊠ u` to `s ⊠ Q u`. It is unique
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). -/
theorem exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_apply (hm : 0 ≤ m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 0 ≤ r)
    (hqr : q ≤ r - m) (hq : q ≤ 0) :
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ' := by
  -- `Q` is a finite sum `R` of chart quantizations up to an operator `Q - R` of order `-∞`.
  obtain ⟨S, e', he', hF₀, hF₁, φ, ψ, _, -, -, -, hdec, -⟩ :=
    exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
      (n := n') (M := N) (V := G₀) (E := F₀) (W := G₁) (F := F₁)
  obtain ⟨b, hS, -⟩ := hdec m Q hQ
  set R := ∑ x ∈ S, (e' x).sectionChartQuantization (he' x) (trivializationAt G₀ F₀ x)
    (trivializationAt G₁ F₁ x) (φ x) (ψ x)
    (((e' x).symm_image_tsupport_subset_source (φ x)).trans (hF₁ x))
    (((e' x).symm_image_tsupport_subset_source (ψ x)).trans (hF₀ x)) (b x)
  -- `1 ⊗ R` by the chart estimates, and `1 ⊗ (Q - R)` as a tensor product of operators of order
  -- `0`.
  obtain ⟨TR, hTR⟩ :=
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_sum_sectionChartQuantization
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
      (b₁ := b₁) hm
      (ι := S) (fun x ↦ he' x) (τ₀ := fun x ↦ trivializationAt G₀ F₀ x)
      (τ₁ := fun x ↦ trivializationAt G₁ F₁ x) (fun x ↦ hF₀ x) (fun x ↦ hF₁ x) (fun x ↦ φ x)
      (fun x ↦ ψ x) (fun x ↦ b x) hψ₀ hρψ₀ hqr
  obtain ⟨TS, hTS⟩ :=
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
      (b₁ := b₁) LinearMap.id (Q - R)
      id_mem_sectionClassicalPseudodifferentialOperators
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
        hS) hψ₀ hρψ₀ hr hq
  refine ⟨TR + TS, fun σ σ' s u hσ hσ' ↦ ?_⟩
  rw [add_apply,
    hTR σ ((s.externalTensorComplex (R u)).prodEuclideanChartedSpace) s u hσ fun p ↦ by
      simp [R, ← Finset.sum_coe_sort S],
    hTS σ ((s.externalTensorComplex ((Q - R) u)).prodEuclideanChartedSpace) s u hσ fun p ↦ by
      simp, ← map_add]
  congr 1
  ext p
  simp only [hσ', ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply]
  rw [← ExternalTensor.tmul_add]
  rw [LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply]
  exact congrArg (s p.1 ⊗ₜ[ℂ] ·) (add_sub_cancel _ _)

end Snd

/-! ### The amplifications of classical operators, from `H^r(M × N)` to `L²(M × N)` -/

section L2

/- The fibres of the external tensor products below carry their Hermitian inner products
(`TauCeti.ExternalTensor.instInnerProductSpace`), and their real structure is the restriction of
scalars `NormedSpace.toModule`, as in `ContMDiffSection.toLp_eq_prodTmul`. The chart terms above are
stated for the real structure `Module.complexToReal`, which agrees with it only up to unfolding;
the proofs pass between the two through local instances. -/

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {ν : Measure N} [IsFiniteMeasure ν]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V₁ E₁]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace G₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle G₀ F₀]
  [VectorBundle ℝ G₀ F₀] [VectorBundle ℂ G₀ F₀]
  [ContMDiffVectorBundle ∞ G₀ F₀ 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm G₀ F₀]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace G₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle G₁ F₁]
  [VectorBundle ℝ G₁ F₁] [VectorBundle ℂ G₁ F₁]
  [ContMDiffVectorBundle ∞ G₁ F₁ 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm G₁ F₁]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V₀ G₀) (π _ (ExternalTensor ℂ E₀ F₀))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
  {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V₀ G₀)}

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [VectorBundle ℝ V₀ E₀]
  [VectorBundle ℝ V₁ E₁] [VectorBundle ℝ G₀ F₀] in
/-- The amplification `A ⊗ 1` of an operator `A` from `L²(E₀, μ)` to `L²(E₁, μ)`, carried to a
map from `L²(E₀ ⊠ F₀, μ ⊗ ν)` to `L²(E₁ ⊠ F₀, μ ⊗ ν)` by
`TauCeti.LpSection.completedTensorProdEquiv`, sends the pointwise tensor `[f ⊠ g]` to
`[A f ⊠ g]`. -/
private theorem completedTensorProdEquiv_comp_rTensorCompletion_prodTmul
    (A : LpSection ℂ V₀ E₀ 2 μ →L[ℂ] LpSection ℂ V₁ E₁ 2 μ) (f : LpSection ℂ V₀ E₀ 2 μ)
    (g : LpSection ℂ G₀ F₀ 2 ν) :
    ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V₁) (V := E₁) (G := G₀) (W := F₀)
      (μ := μ) (ν := ν)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      A.rTensorCompletion (LpSection ℂ G₀ F₀ 2 ν) ∘L
      LpSection.completedTensorProdEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (LpSection.prodTmul f g) = LpSection.prodTmul (A f) g := by
  simp

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [VectorBundle ℝ V₀ E₀]
  [VectorBundle ℝ G₀ F₀] [VectorBundle ℝ G₁ F₁] in
/-- The amplification `1 ⊗ A` of an operator `A` from `L²(F₀, ν)` to `L²(F₁, ν)`, carried to a
map from `L²(E₀ ⊠ F₀, μ ⊗ ν)` to `L²(E₀ ⊠ F₁, μ ⊗ ν)` by
`TauCeti.LpSection.completedTensorProdEquiv`, sends the pointwise tensor `[f ⊠ g]` to
`[f ⊠ A g]`. -/
private theorem completedTensorProdEquiv_comp_lTensorCompletion_prodTmul
    (A : LpSection ℂ G₀ F₀ 2 ν →L[ℂ] LpSection ℂ G₁ F₁ 2 ν) (f : LpSection ℂ V₀ E₀ 2 μ)
    (g : LpSection ℂ G₀ F₀ 2 ν) :
    ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V₀) (V := E₀) (G := G₁) (W := F₁)
      (μ := μ) (ν := ν)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      A.lTensorCompletion (LpSection ℂ V₀ E₀ 2 μ) ∘L
      LpSection.completedTensorProdEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (LpSection.prodTmul f g) = LpSection.prodTmul f (A g) := by
  simp

omit [ContinuousFiberNorm V₀ E₀] in
/-- The chart terms `∑ᵢ Op_{eᵢ}(aᵢ)` of an operator `Γ(E₀) → Γ(E₁)` amplified to
`H^r(M × N; E₀ ⊠ F₀) → L²(E₁ ⊠ F₀, μ ⊗ ν)`: the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul`
into `H⁰`, read in `L²`. -/
private theorem exists_continuousLinearMap_toLp_eq_sum_sectionChartQuantization_tmul
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n') ν) {m r : ℝ} (hm : 0 ≤ m) (hmr : m ≤ r)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) 2 (μ.prod ν),
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀, ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = ((∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) s p.1 ⊗ₜ[ℂ]
          u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          ContMDiffSection.toLp 2 (μ.prod ν) σ' := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  -- Chart data of `E₁ ⊠ F₀` over `M × N`, through which `H⁰` is `L²`.
  obtain ⟨K, c₁, ψ₁, ρ₁, hψ₁, hρ₁, hρψ₁⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
      (M := M × N) (F := ProjectiveTensor ℂ V₁ G₀) (V := ExternalTensor ℂ E₁ F₀)
  -- The chart terms are stated for the real structure `Module.complexToReal` of the fibres.
  obtain ⟨T₁, hT₁⟩ :=
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀)
      (hc₁ := fun i ↦ IsManifold.chart_mem_maximalAtlas (c₁ i)) (ψ₁ := ψ₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
      (b₁ := Module.finBasis ℂ (ProjectiveTensor ℂ V₁ G₀)) (F := F₀) hm he hE₀ hE₁ φ ψ a hψ₀
      hρψ₀ (q := 0) (r := r) (by linarith)
  refine ⟨(sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) _ ψ₁ _ ρ₁ hρ₁ _ (hμ.prod hν) hψ₁
    hρψ₁).toContinuousLinearMap ∘L T₁, fun σ σ' s u hσ hσ' ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, hT₁ σ σ' s u hσ hσ']
  exact sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace _ _ _ _ _ _
    (hμ.prod hν) hψ₁ hρψ₁ σ'

omit [ContinuousFiberNorm V₀ E₀] in
/-- **`P ⊗ 1` up to the amplification of an operator of order `-∞`.** A classical operator
`P : Γ(E₀) → Γ(E₁)` of order `m ≥ 0` differs by an operator `S` of order `-∞` from the sum of its
chart terms, so `P - S` amplified to `M × N` acts from `H^r(M × N; E₀ ⊠ F₀)` to
`L²(E₁ ⊠ F₀, μ ⊗ ν)`. -/
private theorem exists_continuousLinearMap_toLp_eq_sub_apply_tmul
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n') ν) {m r : ℝ} (hm : 0 ≤ m) (hmr : m ≤ r)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯,
      S ∈ sectionSmoothingPseudodifferentialOperators ∧
      ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) 2 (μ.prod ν),
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀, ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = ((P - S) s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          ContMDiffSection.toLp 2 (μ.prod ν) σ' := by
  -- `P - S` is the sum of the chart terms `Op_{eₓ}(aₓ)`, `x ∈ X`.
  obtain ⟨X, e, he, hE₀, hE₁, φ, ψ, ρ, -, -, -, hdec, -⟩ :=
    exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
      (n := n) (M := M) (V := V₀) (E := E₀) (W := V₁) (F := E₁)
  obtain ⟨a, hS, -⟩ := hdec m P hP
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_toLp_eq_sum_sectionChartQuantization_tmul
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (F₀ := F₀) hμ hν hm hmr
    (ι := X) (fun x ↦ he x) (fun x ↦ hE₀ x) (fun x ↦ hE₁ x) (fun x ↦ φ x) (fun x ↦ ψ x)
    (fun x ↦ a x) hψ₀ hρψ₀
  refine ⟨_, hS, T, fun σ σ' s u hσ hσ' ↦ hT σ σ' s u hσ fun p ↦ ?_⟩
  rw [hσ', sub_sub_cancel, Finset.sum_coe_sort X fun x ↦ (e x).sectionChartQuantization (he x)
    (trivializationAt V₀ E₀ x) (trivializationAt V₁ E₁ x) (φ x) (ψ x)
    (((e x).symm_image_tsupport_subset_source (φ x)).trans (hE₁ x))
    (((e x).symm_image_tsupport_subset_source (ψ x)).trans (hE₀ x)) (a x)]

/-- **The amplification `P ⊗ 1` of a classical operator, from `H^r` to `L²` of `M × N`.** Let
`M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts, with finite measures `μ` and `ν` having smooth positive densities, and let `E₀`,
`E₁` be Hermitian bundles over `M` and `F₀` one over `N`. Let `P : Γ(E₀) → Γ(E₁)` be a classical
pseudodifferential operator of order `m ≥ 0`, and `r ≥ m`. Read the sections of `E₀ ⊠ F₀` with
chart and frame data of `M × N` whose cutoffs add up to `1` and whose frame cutoffs are `1` over
them. Then there is a continuous linear map

`P ⊗ 1 : H^r(M × N; E₀ ⊠ F₀) → L²(E₁ ⊠ F₀, μ ⊗ ν)`

sending every pure tensor `s ⊠ u` of smooth sections to the class of `P s ⊠ u`. It is unique
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). -/
theorem exists_continuousLinearMap_toLp_eq_apply_tmul
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n') ν) {m r : ℝ} (hm : 0 ≤ m) (hmr : m ≤ r)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) 2 (μ.prod ν),
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀, ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          ContMDiffSection.toLp 2 (μ.prod ν) σ' := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  obtain ⟨S, hS, T₁, hT₁⟩ := exists_continuousLinearMap_toLp_eq_sub_apply_tmul
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (F₀ := F₀) hμ hν hm hmr
    hP hψ₀ hρψ₀
  set A := sectionLpExtension 2 μ S
  have hA := sectionLpExtension_toLp hμ
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hS) le_rfl ENNReal.one_lt_two ENNReal.ofNat_ne_top
  -- `T = (P - S) ⊗ 1 + U (A ⊗ 1) U⁻¹`, with `A` the extension of `S` to `L²` and `U` the
  -- identification of `L²` of an external tensor product with the completed tensor product.
  refine ⟨T₁ + ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V₁) (V := E₁) (G := G₀)
      (W := F₀) (μ := μ) (ν := ν)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      A.rTensorCompletion (LpSection ℂ G₀ F₀ 2 ν) ∘L
      LpSection.completedTensorProdEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
      sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
        (hm.trans hmr), fun σ σ' s u hσ hσ' ↦ ?_⟩
  -- The two terms send `s ⊠ u` to `[(P - S) s ⊠ u]` and `[S s ⊠ u]`.
  rw [_root_.add_apply, hT₁ σ (((P - S) s).externalTensorComplex u).prodEuclideanChartedSpace s u hσ
      fun _ ↦ by simp,
    ContinuousLinearMap.comp_apply, sectionChartSobolevToLpSection_toSectionChartSobolevSpace,
    ContMDiffSection.toLp_eq_prodTmul s u σ hσ,
    completedTensorProdEquiv_comp_rTensorCompletion_prodTmul, hA,
    ContMDiffSection.toLp_eq_prodTmul ((P - S) s) u _ fun _ ↦ by simp,
    ← LpSection.prodTmul_add_left, ← map_add, LinearMap.sub_apply, sub_add_cancel,
    ContMDiffSection.toLp_eq_prodTmul (P s) u σ' hσ']

omit [ContinuousFiberNorm G₀ F₀] in
/-- The chart terms `∑ᵢ Op_{e'ᵢ}(bᵢ)` of an operator `Γ(F₀) → Γ(F₁)` amplified to
`H^r(M × N; E₀ ⊠ F₀) → L²(E₀ ⊠ F₁, μ ⊗ ν)`: the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_sum_sectionChartQuantization`
into `H⁰`, read in `L²`. -/
private theorem exists_continuousLinearMap_toLp_eq_tmul_sum_sectionChartQuantization
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n') ν) {m r : ℝ} (hm : 0 ≤ m) (hmr : m ≤ r)
    {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) 2 (μ.prod ν),
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀, ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i)
          (φ i) (ψ i) (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
          (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i)) u p.2 :
          ExternalTensor ℂ E₀ F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          ContMDiffSection.toLp 2 (μ.prod ν) σ' := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  -- Chart data of `E₀ ⊠ F₁` over `M × N`, through which `H⁰` is `L²`.
  obtain ⟨K, c₁, ψ₁, ρ₁, hψ₁, hρ₁, hρψ₁⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
      (M := M × N) (F := ProjectiveTensor ℂ V₀ G₁) (V := ExternalTensor ℂ E₀ F₁)
  -- The chart terms are stated for the real structure `Module.complexToReal` of the fibres.
  obtain ⟨T₁, hT₁⟩ :=
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_sum_sectionChartQuantization
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀)
      (hc₁ := fun i ↦ IsManifold.chart_mem_maximalAtlas (c₁ i)) (ψ₁ := ψ₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
      (b₁ := Module.finBasis ℂ (ProjectiveTensor ℂ V₀ G₁)) (E := E₀) hm he' hτ₀ hτ₁ φ ψ b hψ₀
      hρψ₀ (q := 0) (r := r) (by linarith)
  refine ⟨(sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) _ ψ₁ _ ρ₁ hρ₁ _ (hμ.prod hν) hψ₁
    hρψ₁).toContinuousLinearMap ∘L T₁, fun σ σ' s u hσ hσ' ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, hT₁ σ σ' s u hσ hσ']
  exact sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace _ _ _ _ _ _
    (hμ.prod hν) hψ₁ hρψ₁ σ'

omit [ContinuousFiberNorm G₀ F₀] in
/-- **`1 ⊗ Q` up to the amplification of an operator of order `-∞`.** A classical operator
`Q : Γ(F₀) → Γ(F₁)` of order `m ≥ 0` differs by an operator `S` of order `-∞` from the sum of its
chart terms, so `Q - S` amplified to `M × N` acts from `H^r(M × N; E₀ ⊠ F₀)` to
`L²(E₀ ⊠ F₁, μ ⊗ ν)`. -/
private theorem exists_continuousLinearMap_toLp_eq_tmul_sub_apply
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n') ν) {m r : ℝ} (hm : 0 ≤ m) (hmr : m ≤ r)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯,
      S ∈ sectionSmoothingPseudodifferentialOperators ∧
      ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) 2 (μ.prod ν),
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀, ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (Q - S) u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          ContMDiffSection.toLp 2 (μ.prod ν) σ' := by
  -- `Q - S` is the sum of the chart terms `Op_{eₓ}(bₓ)`, `x ∈ X`.
  obtain ⟨X, e, he, hF₀, hF₁, φ, ψ, ρ, -, -, -, hdec, -⟩ :=
    exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
      (n := n') (M := N) (V := G₀) (E := F₀) (W := G₁) (F := F₁)
  obtain ⟨b, hS, -⟩ := hdec m Q hQ
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_toLp_eq_tmul_sum_sectionChartQuantization
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (E₀ := E₀) hμ hν hm hmr
    (ι := X) (fun x ↦ he x) (fun x ↦ hF₀ x) (fun x ↦ hF₁ x) (fun x ↦ φ x) (fun x ↦ ψ x)
    (fun x ↦ b x) hψ₀ hρψ₀
  refine ⟨_, hS, T, fun σ σ' s u hσ hσ' ↦ hT σ σ' s u hσ fun p ↦ ?_⟩
  rw [hσ', sub_sub_cancel, Finset.sum_coe_sort X fun x ↦ (e x).sectionChartQuantization (he x)
    (trivializationAt G₀ F₀ x) (trivializationAt G₁ F₁ x) (φ x) (ψ x)
    (((e x).symm_image_tsupport_subset_source (φ x)).trans (hF₁ x))
    (((e x).symm_image_tsupport_subset_source (ψ x)).trans (hF₀ x)) (b x)]

/-- **The amplification `1 ⊗ Q` of a classical operator, from `H^r` to `L²` of `M × N`.** Let
`M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts, with finite measures `μ` and `ν` having smooth positive densities, and let `E₀` be
a Hermitian bundle over `M` and `F₀`, `F₁` Hermitian bundles over `N`. Let `Q : Γ(F₀) → Γ(F₁)` be a
classical pseudodifferential operator of order `m ≥ 0`, and `r ≥ m`. Read the sections of
`E₀ ⊠ F₀` with chart and frame data of `M × N` whose cutoffs add up to `1` and whose frame cutoffs
are `1` over them. Then there is a continuous linear map

`1 ⊗ Q : H^r(M × N; E₀ ⊠ F₀) → L²(E₀ ⊠ F₁, μ ⊗ ν)`

sending every pure tensor `s ⊠ u` of smooth sections to the class of `s ⊠ Q u`. It is unique
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). -/
theorem exists_continuousLinearMap_toLp_eq_tmul_apply
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n') ν) {m r : ℝ} (hm : 0 ≤ m) (hmr : m ≤ r)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) 2 (μ.prod ν),
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀, ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          ContMDiffSection.toLp 2 (μ.prod ν) σ' := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  obtain ⟨S, hS, T₁, hT₁⟩ := exists_continuousLinearMap_toLp_eq_tmul_sub_apply
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (E₀ := E₀) hμ hν hm hmr
    hQ hψ₀ hρψ₀
  set A := sectionLpExtension 2 ν S
  have hA := sectionLpExtension_toLp hν
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hS) le_rfl ENNReal.one_lt_two ENNReal.ofNat_ne_top
  -- `T = 1 ⊗ (Q - S) + U (1 ⊗ A) U⁻¹`, with `A` the extension of `S` to `L²` and `U` the
  -- identification of `L²` of an external tensor product with the completed tensor product.
  refine ⟨T₁ + ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V₀) (V := E₀) (G := G₁)
      (W := F₁) (μ := μ) (ν := ν)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      A.lTensorCompletion (LpSection ℂ V₀ E₀ 2 μ) ∘L
      LpSection.completedTensorProdEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
      sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀
        (hm.trans hmr), fun σ σ' s u hσ hσ' ↦ ?_⟩
  -- The two terms send `s ⊠ u` to `[s ⊠ (Q - S) u]` and `[s ⊠ S u]`.
  rw [_root_.add_apply, hT₁ σ (s.externalTensorComplex ((Q - S) u)).prodEuclideanChartedSpace s u hσ
      fun _ ↦ by simp,
    ContinuousLinearMap.comp_apply, sectionChartSobolevToLpSection_toSectionChartSobolevSpace,
    ContMDiffSection.toLp_eq_prodTmul s u σ hσ,
    completedTensorProdEquiv_comp_lTensorCompletion_prodTmul, hA,
    ContMDiffSection.toLp_eq_prodTmul s ((Q - S) u) _ fun _ ↦ by simp,
    ← LpSection.prodTmul_add_right, ← map_add, LinearMap.sub_apply, sub_add_cancel,
    ContMDiffSection.toLp_eq_prodTmul s (Q u) σ' hσ']

end L2

end TauCeti
