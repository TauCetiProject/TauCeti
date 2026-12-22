/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import
  TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.ExternalProductCore
public import
  TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.ProductSobolev
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor
import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.ContMDiff
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# The domain of the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` is `H¹(M × N)`

Let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators
of order `1` between Hermitian bundles over compact manifolds `M` and `N`, with elliptic classical
formal adjoints `P'` and `Q'`, and let

`K : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`

be the even-to-odd block `D⁺` of the graded tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` on the `L²`
sections over `M × N` (`HilbertBasis.lpSectionExternalProductBlock`). `K` is defined on the image
in `L²` of `H¹(M × N; E ⊠ E₂) × H¹(M × N; F ⊠ F₂)`, read in the product charts, and agrees there
with a bounded operator `T : H¹(M × N) → L²(M × N)`
(`TauCeti.exists_continuousLinearMap_sectionChartSobolevToLpSection_mem_graph_lpSectionExternalProductBlock`).
This file shows that `K` is no larger: its graph consists exactly of the pairs
`(([x], [y]), T (x, y))`
(`TauCeti.IsSectionClassicalElliptic.mem_graph_lpSectionExternalProductBlock_iff`). So the domain
of `D⁺` is `H¹(M × N)`, and `D⁺` is the partial operator `[x] ↦ T x` with this domain, the form in
which an index criterion for bounded operators `H¹(M × N) → L²(M × N)` reads it.

## The argument

On the spans of the sections with pure tensor values, the elliptic estimates for `D_P` and `D_Q`
bound the `H¹` norm by the graph norm of `K`
(`TauCeti.IsSectionClassicalElliptic.exists_pos_forall_norm_sectionChartReading_sq_add_sq_le`).
These spans are dense (`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`), so
the bound holds on all of `H¹(M × N)`, and the pairs `(([x], [y]), T (x, y))` form a closed
subspace of the graph of `K`. This subspace contains the graph of `K` over its core of pairs of
pointwise external products of smooth sections
(`TauCeti.IsSectionClassicalElliptic.hasCore_lpSectionExternalProductBlock`), so it is the whole
graph (`LinearPMap.HasCore.graph_eq_of_isClosed`).

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators on `M × N`).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph UniformSpace
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap TensorProduct
  BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

variable {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsFiniteMeasure ν] {hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν}
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace ℂ (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂]
  [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂]
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
  {e₂ : ι₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)}
  {t₂ : ι₂ → Trivialization V₂ (π V₂ E₂)} [∀ i, MemTrivializationAtlas (t₂ i)]
  {ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet}
  {b₂ : Module.Basis κ₂ ℂ V₂}
  {hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1}
  {hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1}
  {ι₂' κ₂' : Type*} [Fintype ι₂'] [Fintype κ₂']
  {e₂' : ι₂' → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
  {t₂' : ι₂' → Trivialization W₂ (π W₂ F₂)} [∀ j, MemTrivializationAtlas (t₂' j)]
  {χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet}
  {b₂' : Module.Basis κ₂' ℂ W₂}
  {hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1}
  {hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}

-- Hilbert bases `v` and `w` of eigenvectors of the Hermitian dilations `D_P` and `D_Q`, with real
-- eigenvalues `λ` and `μ`.
variable {ιv ιw : Type*}
  {v : HilbertBasis ιv ℂ (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))} {lam : ιv → ℝ}
  (hv : ∀ i, ∃ hi : v i ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ P zero_le_one).hermitianDilation.domain,
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      zero_le_one).hermitianDilation ⟨v i, hi⟩ = (lam i : ℂ) • v i)
  {w : HilbertBasis ιw ℂ (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))}
  {mu : ιw → ℝ}
  (hw : ∀ j, ∃ hj : w j ∈ (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂'
      φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q zero_le_one).hermitianDilation.domain,
    (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂
      hχφ₂ Q zero_le_one).hermitianDilation ⟨w j, hj⟩ = (mu j : ℂ) • w j)

attribute [local instance] prodEuclideanChartedSpace

variable [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
  [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]

/-- Let `A` be a partial map out of `H₀ × H₁` with `L²` norm, with a core spanned by `s`, and let
`T` be a bounded map out of `X × Y` with `(([ι₀ x], [ι₁ y]), T (x, y))` in the graph of `A`. If
`ι₀` and `ι₁` reach every vector of `s`, and the norms of `X` and `Y` are bounded by the graph norm
of `T` on dense subsets, then the graph of `A` is exactly the set of these pairs. -/
private theorem mem_graph_iff_of_hasCore_span {X Y H₀ H₁ Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : WithLp 2 (H₀ × H₁) →ₗ.[ℂ] Z} {s : Set (WithLp 2 (H₀ × H₁))}
    (hs : A.HasCore (Submodule.span ℂ s)) {ι₀ : X →L[ℂ] H₀} {ι₁ : Y →L[ℂ] H₁}
    {T : X × Y →L[ℂ] Z} (hT : ∀ x y, (WithLp.toLp 2 (ι₀ x, ι₁ y), T (x, y)) ∈ A.graph)
    (hsι : ∀ z ∈ s, ∃ x y, WithLp.toLp 2 (ι₀ x, ι₁ y) = z) {s₀ : Submodule ℂ X}
    {s₁ : Submodule ℂ Y} {C : ℝ}
    (h : ∀ x ∈ s₀, ∀ y ∈ s₁, ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ C * (‖ι₀ x‖ ^ 2 + ‖ι₁ y‖ ^ 2 + ‖T (x, y)‖ ^ 2))
    (hd : Dense (s₀ : Set X) ∧ Dense (s₁ : Set Y))
    (z : WithLp 2 (H₀ × H₁)) (w : Z) :
    (z, w) ∈ A.graph ↔ ∃ x y, WithLp.toLp 2 (ι₀ x, ι₁ y) = z ∧ T (x, y) = w := by
  -- Both sides of the bound are continuous, so it extends from `s₀ × s₁` to `X × Y`.
  replace h (x : X) (y : Y) :
      ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ C * (‖ι₀ x‖ ^ 2 + ‖ι₁ y‖ ^ 2 + ‖T (x, y)‖ ^ 2) :=
    (hd.1.prod hd.2).induction (P := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤
        C * (‖ι₀ p.1‖ ^ 2 + ‖ι₁ p.2‖ ^ 2 + ‖T (p.1, p.2)‖ ^ 2))
      (fun p hp ↦ h p.1 hp.1 p.2 hp.2) (isClosed_le (by fun_prop) (by fun_prop)) (x, y)
  -- The pairs `([x], [y]) ↦ (([x], [y]), T (x, y))` form the range of a bounded map `L`, which is
  -- closed since the bound `h` makes `L` antilipschitz.
  let L : X × Y →L[ℂ] WithLp 2 (H₀ × H₁) × Z :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H₀ H₁).symm.toContinuousLinearMap ∘L
      ι₀.prodMap ι₁).prod T
  have hb : ∀ p, ‖p‖ ≤ (2 * max C 0 + 1).toNNReal * ‖L p‖ := fun ⟨x, y⟩ ↦ by
    have h₁ : ‖WithLp.toLp 2 (ι₀ x, ι₁ y)‖ ≤ ‖L (x, y)‖ := norm_fst_le (L (x, y))
    have h₂ : ‖T (x, y)‖ ≤ ‖L (x, y)‖ := norm_snd_le (L (x, y))
    have h₁' := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₂' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd] at h₁'
    have h₃ : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ max C 0 * (2 * ‖L (x, y)‖ ^ 2) :=
      (h x y).trans (by gcongr; exacts [le_max_left _ _, by linarith])
    rw [Real.coe_toNNReal _ (by positivity), Prod.norm_mk, max_le_iff]
    constructor <;>
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      nlinarith [norm_nonneg (L (x, y)), le_max_right C 0, sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have hcl : IsClosed (LinearMap.range L.toLinearMap : Set (WithLp 2 (H₀ × H₁) × Z)) := by
    rw [LinearMap.coe_range]
    exact (L.antilipschitz_of_bound hb).isClosed_range L.uniformContinuous
  -- By the core property, this closed subspace of the graph of `A` is the whole graph.
  have hG := hs.graph_eq_of_isClosed hcl (by rintro _ ⟨p, rfl⟩; exact hT p.1 p.2)
    (Submodule.span_le.2 fun z hz ↦ ?_)
  · rw [hG, LinearMap.mem_range]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, congrArg Prod.fst hp, congrArg Prod.snd hp⟩,
      fun ⟨x, y, hx, hy⟩ ↦ ⟨(x, y), Prod.ext hx hy⟩⟩
  · obtain ⟨x, y, rfl⟩ := hsι z hz
    exact ⟨L (x, y), ⟨(x, y), rfl⟩, rfl⟩

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] [VectorBundle ℝ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  [∀ x, FiniteDimensional ℂ (E x)] [∀ y, FiniteDimensional ℂ (E₂ y)] in
/-- An element of the span of the smooth sections with pure tensor values in a Sobolev space of
`M × N` is the class of a finite sum of external tensor products of smooth sections. -/
private theorem exists_eq_toSectionChartSobolevSpace_sum
    [∀ p, Module ℝ (ExternalTensor ℂ E E₂ p)]
    [VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)]
    [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂))]
    {ι₀ κ₀ : Type*} [Fintype ι₀] [Fintype κ₀]
    {c₀ : ι₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
    {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
    {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
    {T₀ : ι₀ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
    [∀ k, MemTrivializationAtlas (T₀ k)]
    {ρ₀ : ι₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
    {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
    {b₀ : Module.Basis κ₀ ℂ (ProjectiveTensor ℂ V V₂)} {s : ℝ}
    {x : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ s}
    (hx : x ∈ Submodule.span ℂ (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ s ''
      {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
          (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E E₂ p)})) :
    ∃ (k : ℕ) (f : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (g : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      x = toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ s
        (∑ a, ((f a).externalTensorComplex (g a)).prodEuclideanChartedSpace) := by
  -- An element of the span is `∑ₗ cₗ σₗ`, and each `cₗ σₗ = (cₗ uₗ) ⊠ u'ₗ` is again a pure tensor.
  obtain ⟨k, c, g, rfl⟩ := Submodule.mem_span_set'.1 hx
  choose σ hσ hσx using fun l ↦ (g l).property
  choose u u' huu' using hσ
  refine ⟨k, fun l ↦ c l • u l, u', ?_⟩
  simp only [map_sum, ← hσx, ← map_smul]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
  ext p
  rw [ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, huu' l p,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply,
    ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, ExternalTensor.smul_tmul']

/-- The class in `L²(M × N)` of a finite sum of external tensor products of smooth sections, read
in a Sobolev space of nonnegative order, is the sum of the pointwise tensors of their classes. -/
private theorem sectionChartSobolevToLpSection_toSectionChartSobolevSpace_sum
    {ι₀ κ₀ : Type*} [Fintype ι₀] [Fintype κ₀]
    {c₀ : ι₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
    {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
    {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
    {T₀ : ι₀ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
    [∀ k, MemTrivializationAtlas (T₀ k)]
    {ρ₀ : ι₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
    {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
    {b₀ : Module.Basis κ₀ ℂ (ProjectiveTensor ℂ V V₂)}
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (f : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (g : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    sectionChartSobolevToLpSection (μ.prod ν) hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ (hμ.prod hν) hψ₀ hρψ₀ hs
        (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ s
          (∑ a, ((f a).externalTensorComplex (g a)).prodEuclideanChartedSpace)) =
      ∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f a))
        (ContMDiffSection.toLp 2 ν (g a)) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
    isManifold_prodEuclideanChartedSpace ∞
  rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ ContMDiffSection.toLp_eq_prodTmul _ _ _ fun p ↦ by simp

include hv hw in
/-- The external product block on a pair of finite sums of pointwise tensors of smooth sections:
it sends `(∑ₐ f₀ₐ ⊠ g₀ₐ, ∑_b f₁_b ⊠ g₁_b)` to
`(∑ₐ P f₀ₐ ⊠ g₀ₐ - ∑_b f₁_b ⊠ Q' g₁_b, ∑ₐ f₀ₐ ⊠ Q g₀ₐ + ∑_b P' f₁_b ⊠ g₁_b)`. -/
private theorem sum_prodTmul_toLp_mem_graph_lpSectionExternalProductBlock
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) {k k' : ℕ}
    (f₀ : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (g₀ : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
    (f₁ : Fin k' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (g₁ : Fin k' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    (WithLp.toLp 2 (∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₀ a))
          (ContMDiffSection.toLp 2 ν (g₀ a)),
        ∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₁ a))
          (ContMDiffSection.toLp 2 ν (g₁ a))),
      WithLp.toLp 2 (∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P (f₀ a)))
            (ContMDiffSection.toLp 2 ν (g₀ a)) -
          ∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₁ a))
            (ContMDiffSection.toLp 2 ν (Q' (g₁ a))),
        ∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₀ a))
            (ContMDiffSection.toLp 2 ν (Q (g₀ a))) +
          ∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' (f₁ a)))
            (ContMDiffSection.toLp 2 ν (g₁ a)))) ∈
      (v.lpSectionExternalProductBlock w lam mu).graph := by
  have h₀ := Submodule.sum_mem (v.lpSectionExternalProductBlock w lam mu).graph
    (t := Finset.univ) fun a _ ↦ prodTmul_toLp_mem_graph_lpSectionExternalProductBlock hv hw hP hP'
      hPP' hQ hQ' hQQ' (f₀ a) 0 (g₀ a) 0
  have h₁ := Submodule.sum_mem (v.lpSectionExternalProductBlock w lam mu).graph
    (t := Finset.univ) fun a _ ↦ prodTmul_toLp_mem_graph_lpSectionExternalProductBlock hv hw hP hP'
      hPP' hQ hQ' hQQ' 0 (f₁ a) 0 (g₁ a)
  convert Submodule.add_mem _ h₀ h₁ using 1
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) <;>
    simp [Prod.fst_sum, Prod.snd_sum, WithLp.ofLp_sum, sub_eq_add_neg]

include hv hw in
/-- A bounded operator `T` that agrees on `H¹(M × N)` with the external product block `K` acts on
the pair of classes of `(∑ₐ f₀ₐ ⊠ g₀ₐ, ∑_b f₁_b ⊠ g₁_b)` as `[[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`.
-/
private theorem apply_toSectionChartSobolevSpace_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    ∀ T : sectionChartSobolevSpace (fun ij : ι × ι₂ ↦
          prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hρ₂ ij.2))
        (ProjectiveTensor.basis b b₂) 1 ×
      sectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
          prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
        (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
        (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
        (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hχ ij.1) (hχ₂ ij.2))
        (ProjectiveTensor.basis b' b₂') 1 →L[ℂ]
        WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
          LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      (∀ x y, (WithLp.toLp 2 (sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂)
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he he₂ hψ hψ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ ij.1) (hρψ₂ ij.2))
          zero_le_one x, sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂')
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he' he₂' hφ hφ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hχφ ij.1) (hχφ₂ ij.2))
          zero_le_one y), T (x, y)) ∈
        (v.lpSectionExternalProductBlock w lam mu).graph) →
      ∀ {k k' : ℕ} (f₀ : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (g₀ : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
        (f₁ : Fin k' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (g₁ : Fin k' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
      T (toSectionChartSobolevSpace (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂) 1
            (∑ a, ((f₀ a).externalTensorComplex (g₀ a)).prodEuclideanChartedSpace),
          toSectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂') 1
            (∑ a, ((f₁ a).externalTensorComplex (g₁ a)).prodEuclideanChartedSpace)) =
        WithLp.toLp 2 (∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P (f₀ a)))
              (ContMDiffSection.toLp 2 ν (g₀ a)) -
            ∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₁ a))
              (ContMDiffSection.toLp 2 ν (Q' (g₁ a))),
          ∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₀ a))
              (ContMDiffSection.toLp 2 ν (Q (g₀ a))) +
            ∑ a, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' (f₁ a)))
              (ContMDiffSection.toLp 2 ν (g₁ a))) := fun T hT _ _ f₀ g₀ f₁ g₁ ↦
  (v.lpSectionExternalProductBlock w lam mu).mem_graph_snd_inj (hT _ _)
    (sum_prodTmul_toLp_mem_graph_lpSectionExternalProductBlock hv hw hP hP' hPP' hQ hQ' hQQ' f₀ g₀
      f₁ g₁)
    (by rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace_sum (hμ := hμ) (hν := hν),
      sectionChartSobolevToLpSection_toSectionChartSobolevSpace_sum (hμ := hμ) (hν := hν)])

include hv hw hμ hψ hρψ hφ hχφ hν hψ₂ hρψ₂ hφ₂ hχφ₂ in
/-- On the spans of the sections with pure tensor values in `H¹(M × N; E ⊠ E₂)` and
`H¹(M × N; F ⊠ F₂)`, read in the product charts, the Sobolev norm is bounded by the graph norm of
any bounded operator `T` into `L²` that agrees there with the external product block, with a
constant independent of `T`. -/
private theorem exists_pos_forall_mem_span_norm_sq_add_norm_sq_le
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hP'e : IsSectionClassicalElliptic 1 P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQ'e : IsSectionClassicalElliptic 1 Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    ∃ C : ℝ, 0 < C ∧ ∀ T : sectionChartSobolevSpace (fun ij : ι × ι₂ ↦
          prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hρ₂ ij.2))
        (ProjectiveTensor.basis b b₂) 1 ×
      sectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
          prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
        (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
        (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
        (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hχ ij.1) (hχ₂ ij.2))
        (ProjectiveTensor.basis b' b₂') 1 →L[ℂ]
        WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
          LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      (∀ x y, (WithLp.toLp 2 (sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂)
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he he₂ hψ hψ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ ij.1) (hρψ₂ ij.2))
          zero_le_one x, sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂')
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he' he₂' hφ hφ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hχφ ij.1) (hχφ₂ ij.2))
          zero_le_one y), T (x, y)) ∈
        (v.lpSectionExternalProductBlock w lam mu).graph) →
      ∀ x ∈ Submodule.span ℂ (toSectionChartSobolevSpace (fun ij : ι × ι₂ ↦
          prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hρ₂ ij.2))
        (ProjectiveTensor.basis b b₂) 1 ''
        {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
            (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
          ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E E₂ p)}),
      ∀ y ∈ Submodule.span ℂ (toSectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
          prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
        (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
        (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
        (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hχ ij.1) (hχ₂ ij.2))
        (ProjectiveTensor.basis b' b₂') 1 ''
        {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
            (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
          ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ F F₂ p)}),
      ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ C * (‖sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂)
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he he₂ hψ hψ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ ij.1) (hρψ₂ ij.2))
          zero_le_one x‖ ^ 2 +
        ‖sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂')
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he' he₂' hφ hφ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hχφ ij.1) (hχφ₂ ij.2))
          zero_le_one y‖ ^ 2 + ‖T (x, y)‖ ^ 2) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
    isManifold_prodEuclideanChartedSpace ∞
  obtain ⟨C, hC, h⟩ :=
    IsSectionClassicalElliptic.exists_pos_forall_norm_sectionChartReading_sq_add_sq_le (hμ := hμ)
      (t := t) (ρ := ρ) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (t' := t') (χ := χ) (hχ := hχ)
      (b' := b') (hφ := hφ) (hχφ := hχφ) (hν := hν) (t₂ := t₂) (ρ₂ := ρ₂) (hρ₂ := hρ₂) (b₂ := b₂)
      (hψ₂ := hψ₂) (hρψ₂ := hρψ₂) (t₂' := t₂') (χ₂ := χ₂) (hχ₂ := hχ₂) (b₂' := b₂') (hφ₂ := hφ₂)
      (hχφ₂ := hχφ₂) hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ'
  refine ⟨C, hC, fun T hT x hx y hy ↦ ?_⟩
  obtain ⟨k, f₀, g₀, hx⟩ := exists_eq_toSectionChartSobolevSpace_sum hx
  obtain ⟨k', f₁, g₁, hy⟩ := exists_eq_toSectionChartSobolevSpace_sum hy
  rw [hx, hy, apply_toSectionChartSobolevSpace_sum hv hw hP hP' hPP' hQ hQ' hQQ' T hT,
    WithLp.prod_norm_sq_eq_of_L2,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace_sum (hμ := hμ) (hν := hν),
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace_sum (hμ := hμ) (hν := hν),
    LinearMap.norm_toRangeClosure, LinearMap.norm_toRangeClosure]
  exact h (α := Fin k) (β := Fin k') Finset.univ Finset.univ f₀ g₀ f₁ g₁

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [ContinuousFiberNorm V₂ E₂] [ContinuousFiberNorm W₂ F₂] [∀ x, FiniteDimensional ℂ (E x)]
  [∀ x, FiniteDimensional ℂ (F x)] [∀ y, FiniteDimensional ℂ (E₂ y)]
  [∀ y, FiniteDimensional ℂ (F₂ y)] in
/-- The sections with pure tensor values span dense subspaces of `H¹(M × N; E ⊠ E₂)` and of
`H¹(M × N; F ⊠ F₂)`, read in the product charts
(`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`). -/
private theorem dense_span_toSectionChartSobolevSpace_externalTensor :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    Dense (Submodule.span ℂ (toSectionChartSobolevSpace (fun ij : ι × ι₂ ↦
          prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hρ₂ ij.2))
        (ProjectiveTensor.basis b b₂) 1 ''
          {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
              (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
            ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E E₂ p)}) :
        Set (sectionChartSobolevSpace (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂) 1)) ∧
      Dense (Submodule.span ℂ (toSectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
          prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
        (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
        (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
        (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hχ ij.1) (hχ₂ ij.2))
        (ProjectiveTensor.basis b' b₂') 1 ''
          {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
              (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
            ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ F F₂ p)}) :
        Set (sectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂') 1)) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
    isManifold_prodEuclideanChartedSpace ∞
  exact ⟨dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul (fun ij : ι × ι₂ ↦
        prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hρ₂ ij.2))
      (ProjectiveTensor.basis b b₂) 1,
    dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul (fun ij : ι' × ι₂' ↦
        prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
      (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
      (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
      (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hχ ij.1) (hχ₂ ij.2))
      (ProjectiveTensor.basis b' b₂') 1⟩

/-- The pairs of pointwise external products of smooth sections spanning the core of the external
product block lie in the image of `H¹(M × N; E ⊠ E₂) × H¹(M × N; F ⊠ F₂)`. -/
private theorem exists_toLp_eq_toLp_prodTmul :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    ∀ z ∈ {z | ∃ (u₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
          (u₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
          (v₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
          (v₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
        WithLp.toLp 2 (LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀)
          (ContMDiffSection.toLp 2 ν v₀), LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₁)
          (ContMDiffSection.toLp 2 ν v₁)) = z},
      ∃ x y, WithLp.toLp 2 (sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂)
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he he₂ hψ hψ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ ij.1) (hρψ₂ ij.2))
          zero_le_one x, sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂')
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he' he₂' hφ hφ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hχφ ij.1) (hχφ₂ ij.2))
          zero_le_one y) = z := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
    isManifold_prodEuclideanChartedSpace ∞
  rintro _ ⟨u₀, u₁, v₀, v₁, rfl⟩
  refine ⟨toSectionChartSobolevSpace (fun ij : ι × ι₂ ↦
      prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
    (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
    (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
    (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
    (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ ij.1) (hρ₂ ij.2))
    (ProjectiveTensor.basis b b₂) 1
      (∑ _ : Fin 1, (u₀.externalTensorComplex v₀).prodEuclideanChartedSpace),
    toSectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
      prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
    (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
    (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
    (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
    (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hχ ij.1) (hχ₂ ij.2))
    (ProjectiveTensor.basis b' b₂') 1
      (∑ _ : Fin 1, (u₁.externalTensorComplex v₁).prodEuclideanChartedSpace), ?_⟩
  rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace_sum (hμ := hμ) (hν := hν)
      (f := fun _ ↦ u₀) (g := fun _ ↦ v₀),
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace_sum (hμ := hμ) (hν := hν)
      (f := fun _ ↦ u₁) (g := fun _ ↦ v₁), Fin.sum_univ_one, Fin.sum_univ_one]

include hv hw hμ hψ hρψ hφ hχφ hν hψ₂ hρψ₂ hφ₂ hχφ₂ in
/-- **The even-to-odd block `D⁺` of `D_P ⊗ 1 + Γ ⊗ D_Q` has domain `H¹(M × N)`.** Let `E` and
`E₂` carry smooth Hermitian metrics, let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic
classical pseudodifferential operators of order `1` with elliptic classical formal adjoints `P'`
and `Q'`, and let `K` be the external product block of `D_P ⊗ 1 + Γ ⊗ D_Q` on the `L²` sections
over `M × N`. Let

`T : H¹(M × N; E ⊠ E₂) × H¹(M × N; F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`,

with the Sobolev spaces read in the product charts, be a bounded operator with `K ([x], [y]) =
T (x, y)` for the classes `([x], [y])` in `L²` of all pairs of Sobolev sections, such as the one of
(`TauCeti.exists_continuousLinearMap_sectionChartSobolevToLpSection_mem_graph_lpSectionExternalProductBlock`).
Then the graph of `K` consists exactly of the pairs `(([x], [y]), T (x, y))`: `K` is the partial
operator `[x] ↦ T x` whose domain is the image of `H¹(M × N)` in `L²`. -/
theorem IsSectionClassicalElliptic.mem_graph_lpSectionExternalProductBlock_iff
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hP'e : IsSectionClassicalElliptic 1 P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQ'e : IsSectionClassicalElliptic 1 Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
      isManifold_prodEuclideanChartedSpace ∞
    ∀ T : sectionChartSobolevSpace (fun ij : ι × ι₂ ↦
          prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hρ₂ ij.2))
        (ProjectiveTensor.basis b b₂) 1 ×
      sectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
          prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
        (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
        (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
        (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hχ ij.1) (hχ₂ ij.2))
        (ProjectiveTensor.basis b' b₂') 1 →L[ℂ]
        WithLp 2 (LpSection ℂ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) 2 (μ.prod ν) ×
          LpSection ℂ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) 2 (μ.prod ν)),
      (∀ x y, (WithLp.toLp 2 (sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂)
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he he₂ hψ hψ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ ij.1) (hρψ₂ ij.2))
          zero_le_one x, sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂')
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he' he₂' hφ hφ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hχφ ij.1) (hχφ₂ ij.2))
          zero_le_one y), T (x, y)) ∈
        (v.lpSectionExternalProductBlock w lam mu).graph) →
      ∀ z w', (z, w') ∈ (v.lpSectionExternalProductBlock w lam mu).graph ↔
        ∃ x y, WithLp.toLp 2 (sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂)
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he he₂ hψ hψ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ ij.1) (hρψ₂ ij.2))
          zero_le_one x, sectionChartSobolevToLpSection (μ.prod ν) (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂')
          (hμ.prod hν) (sum_cutoffPullback_prodEuclideanCutoff_one_apply he' he₂' hφ hφ₂)
          (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hχφ ij.1) (hχφ₂ ij.2))
          zero_le_one y) = z ∧ T (x, y) = w' := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : IsManifold 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N) :=
    isManifold_prodEuclideanChartedSpace ∞
  obtain ⟨C, -, h⟩ := exists_pos_forall_mem_span_norm_sq_add_norm_sq_le hv hw hE hP hPe hP' hP'e
    hPP' hE₂ hQ hQe hQ' hQ'e hQQ'
  -- The core of `K` lies in the image of `H¹`, and the classes of the sections with pure tensor
  -- values span dense subspaces of the two Sobolev spaces.
  exact fun T hT ↦ mem_graph_iff_of_hasCore_span
    (hPe.hasCore_lpSectionExternalProductBlock hv hw hE hP hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ')
    hT (exists_toLp_eq_toLp_prodTmul (hμ := hμ) (he := he) (hρ := hρ) (hψ := hψ) (hρψ := hρψ)
      (he' := he') (hχ := hχ) (hφ := hφ) (hχφ := hχφ) (hν := hν) (he₂ := he₂) (hρ₂ := hρ₂)
      (hψ₂ := hψ₂) (hρψ₂ := hρψ₂) (he₂' := he₂') (hχ₂ := hχ₂) (hφ₂ := hφ₂) (hχφ₂ := hχφ₂)) (h T hT)
    (dense_span_toSectionChartSobolevSpace_externalTensor (he := he) (hρ := hρ) (he' := he')
      (hχ := hχ) (he₂ := he₂) (hρ₂ := hρ₂) (he₂' := he₂') (hχ₂ := hχ₂))

end TauCeti
