/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor.Norm
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
import TauCeti.Analysis.InnerProductSpace.TensorProduct

/-!
# The `H¹` norm on a product against the partial Sobolev spaces with `L²` factors

Let `V → M` and `W → N` be smooth complex vector bundles with Hermitian fibres over compact
manifolds, with finite measures `μ` and `ν` having smooth positive densities, and read sections of
the external tensor product `V ⊠ W` over `M × N` with the product data built from chart partitions
of `V` and `W`. For a finite sum `w = ∑ₐ uₐ ⊠ vₐ` of external tensor products of smooth sections,
the chart norm of `w` in `H¹(M × N)` is equivalent, uniformly in the sum, to the norm of
`∑ₐ uₐ ⊗ vₐ` in the intersection of the partial Sobolev spaces
`H¹(M; V) ⊗ L²(W, ν)` and `L²(V, μ) ⊗ H¹(N; W)`: there is `C > 0` with

`‖∑ₐ uₐ ⊗ vₐ‖²_{H¹ ⊗ L²} + ‖∑ₐ uₐ ⊗ vₐ‖²_{L² ⊗ H¹} ≤ C ‖w‖²_{H¹(M × N)}` and
`‖w‖²_{H¹(M × N)} ≤ C (‖∑ₐ uₐ ⊗ vₐ‖²_{H¹ ⊗ L²} + ‖∑ₐ uₐ ⊗ vₐ‖²_{L² ⊗ H¹})`

(`TauCeti.exists_pos_forall_norm_sq_add_norm_sq_le_and_norm_sectionChartReading_one_sq_le`).
Here the `H¹` factors are read through their chart readings of order `1`
(`TauCeti.sectionChartReading`), whose norm is the norm of the Sobolev space `H¹(M; V)`
(`TauCeti.sectionChartSobolevSpace`), `L²(W, ν)` is the space `TauCeti.LpSection` of `L²` sections
for `ν` and the fibre metric, and the tensor products are Mathlib's tensor products of inner product
spaces.

The equality `TauCeti.norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul`
gives the same statement, as an identity, with the chart norms of order `0` in place of the `L²`
norms. The chart norm of order `0` and the `L²` norm are equivalent
(`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`), and applying a bounded operator to one
factor of a sum of pure tensors multiplies its norm by at most the norm of the operator
(`TensorProduct.norm_sum_tmul_apply_le`, `TensorProduct.norm_sum_apply_tmul_le`), so the identity
becomes the two inequalities. The norm of order `0` on `M × N` is absorbed by the norm of order
`1`.

For first-order elliptic operators `P` and `Q`, the intersection of the partial Sobolev spaces is
the domain of the product `D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their realizations,
and its norm is equivalent to the graph norm, so these inequalities compare that graph norm with the
Sobolev norm of `M × N` on finite sums of products of smooth sections.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the external product of elliptic operators on `V ⊠ W` over `M × N`).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections defined through charts, local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold TensorProduct Distributions InnerProductSpace BesselPotentialSpace

universe u

namespace TauCeti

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

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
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

omit [Fintype κ] in
/-- A bounded operator from the chart readings of order `0` of sections of `V` to `L²(V, μ)` that
sends the readings of every smooth section to its class: the orthogonal projection onto `H⁰(M; V)`
followed by `H⁰(M; V) ≃ L²(V, μ)`. -/
private theorem exists_apply_sectionChartReading_zero_eq_toLp [Finite κ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) :
    ∃ A : (PiLp 2 fun _ : ι × κ ↦ H^{(0 : ℝ)}(CoordinateSpace n)) →L[ℂ] LpSection ℂ F V 2 μ,
      ∀ u, A (sectionChartReading he ψ t ρ hρ b 0 u) = ContMDiffSection.toLp 2 μ u := by
  have := Fintype.ofFinite κ
  refine ⟨(sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ :
      sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ] LpSection ℂ F V 2 μ) ∘L
    (sectionChartSobolevSpace he ψ t ρ hρ b 0).orthogonalProjectionOnto, fun u ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ← LinearMap.coe_toRangeClosure,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, ContinuousLinearEquiv.coe_coe,
    sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]

omit [Fintype κ] in
/-- A bounded operator from `L²(V, μ)` to the chart readings of order `0` that sends the class of
every smooth section to its readings: `L²(V, μ) ≃ H⁰(M; V)` followed by the inclusion. -/
private theorem exists_apply_toLp_eq_sectionChartReading_zero [Finite κ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) :
    ∃ B : LpSection ℂ F V 2 μ →L[ℂ] PiLp 2 fun _ : ι × κ ↦ H^{(0 : ℝ)}(CoordinateSpace n),
      ∀ u, B (ContMDiffSection.toLp 2 μ u) = sectionChartReading he ψ t ρ hρ b 0 u := by
  have := Fintype.ofFinite κ
  refine ⟨(sectionChartSobolevSpace he ψ t ρ hρ b 0).subtypeL ∘L
    ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm :
      LpSection ℂ F V 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b 0), fun u ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp, Submodule.subtypeL_apply,
    LinearMap.coe_toRangeClosure]

/-- The arithmetic of the comparison: from the identity `r₁² + r₀² = x₀² + y₀²` with `r₀ ≤ r₁`,
and comparisons of `x`, `y` with `x₀`, `y₀` in both directions, `x² + y²` and `r₁²` bound each
other. -/
private theorem sq_add_sq_le_and_sq_le {x y x₀ y₀ r₀ r₁ a a' b b' : ℝ} (hx₀ : 0 ≤ x₀)
    (hy₀ : 0 ≤ y₀) (hr₀ : 0 ≤ r₀) (hid : r₁ ^ 2 + r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2) (h01 : r₀ ≤ r₁)
    (hxx : 0 ≤ x) (hyy : 0 ≤ y) (hx : x ≤ a * x₀) (hy : y ≤ a' * y₀) (hx' : x₀ ≤ b * x)
    (hy' : y₀ ≤ b' * y) :
    x ^ 2 + y ^ 2 ≤ (2 * (a' ^ 2 + a ^ 2) + (b' ^ 2 + b ^ 2) + 1) * r₁ ^ 2 ∧
      r₁ ^ 2 ≤ (2 * (a' ^ 2 + a ^ 2) + (b' ^ 2 + b ^ 2) + 1) * (x ^ 2 + y ^ 2) := by
  have sx : x ^ 2 ≤ a ^ 2 * x₀ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hxx hx 2
  have sy : y ^ 2 ≤ a' ^ 2 * y₀ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hyy hy 2
  have sx' : x₀ ^ 2 ≤ b ^ 2 * x ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hx₀ hx' 2
  have sy' : y₀ ^ 2 ≤ b' ^ 2 * y ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hy₀ hy' 2
  have s01 : r₀ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hr₀ h01 2
  constructor
  · nlinarith [mul_nonneg (sq_nonneg a') (sq_nonneg x₀), mul_nonneg (sq_nonneg a) (sq_nonneg y₀),
      mul_nonneg (add_nonneg (sq_nonneg a') (sq_nonneg a)) (sub_nonneg.2 s01),
      mul_nonneg (add_nonneg (sq_nonneg b') (sq_nonneg b)) (sq_nonneg r₁), sq_nonneg r₁]
  · nlinarith [mul_nonneg (sq_nonneg b') (sq_nonneg x), mul_nonneg (sq_nonneg b) (sq_nonneg y),
      mul_nonneg (mul_nonneg two_pos.le (add_nonneg (sq_nonneg a') (sq_nonneg a)))
        (add_nonneg (sq_nonneg x) (sq_nonneg y)), sq_nonneg r₀, sq_nonneg x, sq_nonneg y]

/-- **The `H¹` norm on a product against the partial Sobolev spaces.** Let `V → M` and `W → N`
carry Hermitian fibres over compact manifolds with finite measures `μ`, `ν` having smooth positive
densities, and read sections of `V ⊠ W` over `M × N` with the product data of chart partitions
`(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` of `V` and `(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` of `W`. There is `C > 0` such that for
every finite family of smooth sections `uₐ` of `V`, `vₐ` of `W` and `σₐ` of `V ⊠ W` with
`σₐ (x, y) = uₐ x ⊗ vₐ y`, the sum `w = ∑ₐ σₐ` satisfies

`‖∑ₐ uₐ ⊗ vₐ‖²_{H¹ ⊗ L²} + ‖∑ₐ uₐ ⊗ vₐ‖²_{L² ⊗ H¹} ≤ C ‖w‖²_{H¹(M × N)}` and
`‖w‖²_{H¹(M × N)} ≤ C (‖∑ₐ uₐ ⊗ vₐ‖²_{H¹ ⊗ L²} + ‖∑ₐ uₐ ⊗ vₐ‖²_{L² ⊗ H¹})`.

Here `H¹` is read through the chart readings of order `1`, `L²` is `L²(V, μ)` or `L²(W, ν)`, and the
tensor products are those of inner product spaces. -/
theorem exists_pos_forall_norm_sq_add_norm_sq_le_and_norm_sectionChartReading_one_sq_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hν : HasSmoothPositiveDensity (CoordinateSpace m) ν)
    (hφ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 y = 1)
    (hχφ : ∀ j, ∀ z ∈ tsupport (φ j), χ j ((e' j).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
        𝓘(ℝ, CoordinateSpace (n + m)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} (s : Finset α) (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
      (v : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
      (σ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯),
      (∀ a ∈ s, ∀ p, σ a p = (u a p.1 ⊗ₜ[ℂ] v a p.2 : ExternalTensor ℂ V W p)) →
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
          (ProjectiveTensor.basis b b') 1 (∑ a ∈ s, σ a)‖ ^ 2 ∧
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
            sectionChartReading he' φ t' χ hχ b' 1 (v a)‖ ^ 2) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
      𝓘(ℝ, CoordinateSpace (n + m)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  obtain ⟨AV, hAV⟩ := exists_apply_sectionChartReading_zero_eq_toLp he ψ t ρ hρ b hμ hψ hρψ
  obtain ⟨AW, hAW⟩ := exists_apply_sectionChartReading_zero_eq_toLp he' φ t' χ hχ b' hν hφ hχφ
  obtain ⟨BV, hBV⟩ := exists_apply_toLp_eq_sectionChartReading_zero he ψ t ρ hρ b hμ hψ hρψ
  obtain ⟨BW, hBW⟩ := exists_apply_toLp_eq_sectionChartReading_zero he' φ t' χ hχ b' hν hφ hχφ
  set K := ‖AV‖ ^ 2 + ‖AW‖ ^ 2
  set L := ‖BV‖ ^ 2 + ‖BW‖ ^ 2
  refine ⟨2 * K + L + 1, by positivity, fun s u v σ hσ ↦ ?_⟩
  have hid := norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul he ψ t ρ hρ
    b he' φ t' χ hχ b' s u v σ hσ
  have h01 := norm_sectionChartReading_le_of_le (fun ij : ι × ι' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
    (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
    (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
    (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
    (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ ij.1) (hχ ij.2))
    (ProjectiveTensor.basis b b') zero_le_one (∑ a ∈ s, σ a)
  -- The four comparisons of the chart norms of order `0` with the `L²` norms.
  have hX := TensorProduct.norm_sum_tmul_apply_le s
    (fun a ↦ sectionChartReading he ψ t ρ hρ b 1 (u a))
    (fun a ↦ sectionChartReading he' φ t' χ hχ b' 0 (v a)) AW
  have hY := TensorProduct.norm_sum_apply_tmul_le s
    (fun a ↦ sectionChartReading he ψ t ρ hρ b 0 (u a))
    (fun a ↦ sectionChartReading he' φ t' χ hχ b' 1 (v a)) AV
  have hX' := TensorProduct.norm_sum_tmul_apply_le s
    (fun a ↦ sectionChartReading he ψ t ρ hρ b 1 (u a)) (fun a ↦ ContMDiffSection.toLp 2 ν (v a)) BW
  have hY' := TensorProduct.norm_sum_apply_tmul_le s (fun a ↦ ContMDiffSection.toLp 2 μ (u a))
    (fun a ↦ sectionChartReading he' φ t' χ hχ b' 1 (v a)) BV
  simp only [hAV, hAW, hBV, hBW] at hX hY hX' hY'
  exact sq_add_sq_le_and_sq_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hid h01
    (norm_nonneg _) (norm_nonneg _) hX hY hX' hY'

end TauCeti
