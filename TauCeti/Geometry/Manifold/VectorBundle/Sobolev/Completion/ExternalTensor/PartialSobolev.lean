/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor.Norm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2.TensorProduct

/-!
# The `H¹` norm of a product and the partial Sobolev spaces

Let `V → M` and `W → N` be smooth complex vector bundles with Hermitian fibres over compact
manifolds modelled on `ℝⁿ` and `ℝᵐ`, let `μ` and `ν` be finite measures on `M` and `N` with smooth
positive densities, and chart `M × N` on `ℝⁿ⁺ᵐ` by products of charts
(`TauCeti.prodEuclideanChartedSpace`). Read the sections of `V ⊠ W` with the product of chart
partitions of `V` and of `W`, so that `H¹(M × N; V ⊠ W)` is normed by the chart readings
(`TauCeti.sectionChartReading`) of order `1` for these product data.

This file compares, for finite sums `w = ∑ₐ uₐ ⊠ vₐ` of external tensor products of smooth
sections, the norm of `H¹(M × N; V ⊠ W)` with the norms of the two partial Sobolev spaces

`H¹(M; V) ⊗ L²(W, ν)` and `L²(V, μ) ⊗ H¹(N; W)`,

in which the `H¹` factor is read in the Hilbert sum `⨁ H¹(ℝⁿ)` of its chart readings, of which the
Sobolev space `H¹(M; V)` (`TauCeti.sectionChartSobolevSpace`) is a closed subspace, and the `L²`
factor is the Hilbert space `TauCeti.LpSection`: there is `C > 0` such that

`‖w‖²_{H¹(M × N)} ≤ C (‖x‖² + ‖y‖²)` and `‖x‖² + ‖y‖² ≤ C ‖w‖²_{H¹(M × N)}`

for `x = ∑ₐ uₐ ⊗ [vₐ]` and `y = ∑ₐ [uₐ] ⊗ vₐ`
(`TauCeti.exists_pos_forall_norm_sectionChartReading_one_sq_le_and_le_of_forall_apply_eq_tmul`).

These spaces are algebraic tensor products for one pair of bundles. For an external product
`D = D_P ⊗ 1 + Γ ⊗ D_Q` of elliptic operators of orders `m` and `m₂`, the domain of `D` is the
intersection of the completed tensor products `(H^m(M; E) ⊕ H^m(M; F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))` and
`(L²(E) ⊕ L²(F)) ⊗̂ (H^{m₂}(N; E₂) ⊕ H^{m₂}(N; F₂))`, whose norm is equivalent to the graph norm
of `D` (`exists_pos_forall_norm_sq_add_norm_sq_le_and_le_gradedTensorSum_hermitianDilation` in the
namespace `TauCeti.IsSectionClassicalElliptic`). For `m = m₂ = 1` and bundles `V` and `W` among
`E`, `F` and `E₂`, `F₂`, the completions of the spaces of this file are summands of these partial
Sobolev spaces, and the comparison here is the ingredient, summand by summand, for bounding the
chart norm of `H¹(M × N)` by that graph norm on finite sums of products of smooth sections; the
splitting into the summands `V ⊠ W` and the passage to the completions are not made here.

The identity `‖w‖²_{H¹} + ‖w‖²_{L²} = ‖x'‖² + ‖y'‖²` of
`TauCeti.norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul` holds for the
tensor products `x'`, `y'` in which the `L²` factors are also read in charts, in the Hilbert sums
`⨁ L²(ℝⁿ)` and `⨁ L²(ℝᵐ)`. On a compact manifold the chart norm of order `0` and the norm of `L²`
are equivalent (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`), and so are the norms of
finite sums of tensors in which one factor is read in either way
(`TauCeti.exists_pos_forall_norm_sum_tmul_sectionChartReading_zero_sq_le_and_le` and
`TauCeti.exists_pos_forall_norm_sum_sectionChartReading_zero_tmul_sq_le_and_le`). Since
`‖w‖_{L²} ≤ ‖w‖_{H¹}` for the chart readings, the comparison follows.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the external product of elliptic operators on `V ⊠ W` over `M × N`).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections defined through charts, local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti TensorProduct
open scoped ContDiff Manifold Distributions BesselPotentialSpace

namespace TauCeti

/-- The arithmetic combining the norm identity of the chart readings with the comparisons of the
factors: from `r₁ + r₀ = x' + y'`, `r₀ ≤ r₁`, `x' ≤ D₁ x`, `x ≤ D₁ x'`, `y' ≤ D₂ y` and `y ≤ D₂ y'`
for nonnegative quantities follow `r₁ ≤ C (x + y)` and `x + y ≤ C r₁`. -/
private theorem le_mul_add_and_add_le_mul_of_add_eq {r₁ r₀ x y x' y' D₁ D₂ : ℝ}
    (hid : r₁ + r₀ = x' + y') (hle : r₀ ≤ r₁) (hr₀ : 0 ≤ r₀) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : 0 ≤ x') (hy' : 0 ≤ y') (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (h₁ : x' ≤ D₁ * x)
    (h₂ : y' ≤ D₂ * y) (h₃ : x ≤ D₁ * x') (h₄ : y ≤ D₂ * y') :
    r₁ ≤ (2 * (D₁ + D₂) + 1) * (x + y) ∧ x + y ≤ (2 * (D₁ + D₂) + 1) * r₁ := by
  have hDid := congrArg ((D₁ + D₂) * ·) hid
  have hDle := mul_le_mul_of_nonneg_left hle (add_nonneg hD₁ hD₂)
  simp only [mul_add, add_mul] at hDid hDle
  constructor
  · linarith [mul_nonneg hD₁ hx, mul_nonneg hD₁ hy, mul_nonneg hD₂ hx, mul_nonneg hD₂ hy]
  · linarith [mul_nonneg hD₁ hy', mul_nonneg hD₂ hx', mul_nonneg hD₁ (hr₀.trans hle),
      mul_nonneg hD₂ (hr₀.trans hle)]

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]
  {μ : Measure M} [IsFiniteMeasure μ] {ν : Measure N} [IsFiniteMeasure ν]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, NormedAddCommGroup (W y)]
  [∀ y, InnerProductSpace ℂ (W y)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] [ContinuousFiberNorm G W]

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + m))]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ F)
  {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace m)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization G (π G W)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ G)

/-- **The `H¹` norm of a product and the partial Sobolev spaces.** Let `μ` and `ν` have smooth
positive densities, and read sections of `V ⊠ W` over `M × N` with the product data of chart
partitions `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` of `V` and `(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` of `W`. There is `C > 0` such
that, whenever `σₐ (x, y) = uₐ x ⊗ vₐ y` for every `a ∈ s`, the chart readings of `w = ∑ₐ σₐ` of
order `1` and the vectors `x = ∑ₐ uₐ ⊗ [vₐ]` of `⨁ H¹(ℝⁿ) ⊗ L²(W, ν)` and `y = ∑ₐ [uₐ] ⊗ vₐ` of
`L²(V, μ) ⊗ ⨁ H¹(ℝᵐ)`, in which `uₐ` and `vₐ` are read by their chart readings of order `1`,
satisfy

`‖w‖²_{H¹} ≤ C (‖x‖² + ‖y‖²)` and `‖x‖² + ‖y‖² ≤ C ‖w‖²_{H¹}`. -/
theorem exists_pos_forall_norm_sectionChartReading_one_sq_le_and_le_of_forall_apply_eq_tmul
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hν : HasSmoothPositiveDensity (CoordinateSpace m) ν)
    (hφ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 y = 1)
    (hχφ : ∀ j, ∀ z ∈ tsupport (φ j), χ j ((e' j).symm z) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} (s : Finset α) (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
      (v : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
      (σ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯),
      (∀ a ∈ s, ∀ p, σ a p = (u a p.1 ⊗ₜ[ℂ] v a p.2 : ExternalTensor ℂ V W p)) →
      ‖sectionChartReading (fun ij : ι × ι' ↦
          OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hχ ij.2))
        (ProjectiveTensor.basis b b') 1 (∑ a ∈ s, σ a)‖ ^ 2 ≤
        C * (‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (u a) ⊗ₜ[ℂ]
            ContMDiffSection.toLp 2 ν (v a)‖ ^ 2 +
          ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (u a) ⊗ₜ[ℂ]
            sectionChartReading he' φ t' χ hχ b' 1 (v a)‖ ^ 2) ∧
      ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (u a) ⊗ₜ[ℂ]
            ContMDiffSection.toLp 2 ν (v a)‖ ^ 2 +
          ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (u a) ⊗ₜ[ℂ]
            sectionChartReading he' φ t' χ hχ b' 1 (v a)‖ ^ 2 ≤
        C * ‖sectionChartReading (fun ij : ι × ι' ↦
          OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hχ ij.2))
        (ProjectiveTensor.basis b b') 1 (∑ a ∈ s, σ a)‖ ^ 2 := by
  -- Tensoring with the chart readings of order `0` or with `L²`, on either factor.
  obtain ⟨D₁, hD₁, H₁⟩ :=
    exists_pos_forall_norm_sum_tmul_sectionChartReading_zero_sq_le_and_le he' φ t' χ hχ b' hν hφ hχφ
  obtain ⟨D₂, hD₂, H₂⟩ :=
    exists_pos_forall_norm_sum_sectionChartReading_zero_tmul_sq_le_and_le he ψ t ρ hρ b hμ hψ hρψ
  refine ⟨2 * (D₁ + D₂) + 1, by positivity, fun {α} s u v σ hσ ↦ ?_⟩
  -- The chart readings of `w` of orders `1` and `0`, and the identity relating them to the tensor
  -- products of chart readings. It is stated for the real structure `Module.complexToReal` of the
  -- fibres of `V ⊠ W`, which is the one found here up to definitional unfolding.
  set R1 := sectionChartReading (fun ij : ι × ι' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
    (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
    (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
    (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
    (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ ij.1) (hχ ij.2))
    (ProjectiveTensor.basis b b') 1 (∑ a ∈ s, σ a)
  set R0 := sectionChartReading (fun ij : ι × ι' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
    (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
    (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
    (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
    (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ ij.1) (hχ ij.2))
    (ProjectiveTensor.basis b b') 0 (∑ a ∈ s, σ a)
  have hid : ‖R1‖ ^ 2 + ‖R0‖ ^ 2 =
      ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (u a) ⊗ₜ[ℂ]
          sectionChartReading he' φ t' χ hχ b' 0 (v a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 0 (u a) ⊗ₜ[ℂ]
          sectionChartReading he' φ t' χ hχ b' 1 (v a)‖ ^ 2 := by
    let : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ Module.complexToReal _
    have : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) := ‹_›
    have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
      𝓘(ℝ, CoordinateSpace (n + m)) := ‹_›
    exact norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul he ψ t ρ hρ
      b he' φ t' χ hχ b' s u v σ hσ
  have hle : ‖R0‖ ^ 2 ≤ ‖R1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sectionChartReading_le_of_le _ _ _ _ _ _ zero_le_one _) 2
  -- The comparisons of the factors read in charts or in `L²`.
  obtain ⟨h₁, h₃⟩ := H₁ s (fun a ↦ sectionChartReading he ψ t ρ hρ b 1 (u a)) v
  obtain ⟨h₂, h₄⟩ := H₂ s u (fun a ↦ sectionChartReading he' φ t' χ hχ b' 1 (v a))
  exact le_mul_add_and_add_le_mul_of_add_eq hid hle (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) hD₁.le hD₂.le h₁ h₂ h₃ h₄

end TauCeti
