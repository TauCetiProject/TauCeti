/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor.Norm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor

/-!
# `H¹` of a product in the completed partial Sobolev spaces

Let `V → M` and `W → N` be smooth complex vector bundles over compact manifolds modelled on `ℝⁿ`
and `ℝᵐ`, chart `M × N` by products of charts (`TauCeti.prodEuclideanChartedSpace`), and read
sections of the external tensor product `V ⊠ W` with the product data built from chart data of
`V` and `W`, as in
`TauCeti.norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul`.

This file maps the Sobolev space `H¹(M × N; V ⊠ W)` of these data into the two completed partial
Sobolev spaces `H¹(M; V) ⊗̂ H⁰(N; W)` and `H⁰(M; V) ⊗̂ H¹(N; W)`. There are continuous linear maps

`Φ₁ : H¹(M × N; V ⊠ W) → H¹(M; V) ⊗̂ H⁰(N; W)`,
`Φ₂ : H¹(M × N; V ⊠ W) → H⁰(M; V) ⊗̂ H¹(N; W)`

(`TauCeti.sectionChartSobolevToCompletedTensorOneZero`,
`TauCeti.sectionChartSobolevToCompletedTensorZeroOne`) sending a smooth section with pure tensor
values `(x, y) ↦ u x ⊗ v y` to `u ⊗ v`
(`TauCeti.sectionChartSobolevToCompletedTensorOneZero_toSectionChartSobolevSpace`,
`TauCeti.sectionChartSobolevToCompletedTensorZeroOne_toSectionChartSobolevSpace`), such that for
every `w ∈ H¹(M × N; V ⊠ W)`

`‖Φ₁ w‖² + ‖Φ₂ w‖² = ‖w‖²_{H¹} + ‖w‖²_{H⁰}`

(`TauCeti.norm_sectionChartSobolevToCompletedTensorOneZero_sq_add_norm_sq`). Since the `H⁰` norm
is at most the `H¹` norm, `‖w‖²_{H¹} ≤ ‖Φ₁ w‖² + ‖Φ₂ w‖² ≤ 2 ‖w‖²_{H¹}`
(`TauCeti.norm_sq_le_norm_sectionChartSobolevToCompletedTensorOneZero_sq_add_norm_sq_and_le`).
The two maps agree in `H⁰(M; V) ⊗̂ H⁰(N; W)` after the inclusions `H¹ ⊆ H⁰` of the factors
(`TauCeti.rTensorCompletion_sectionChartSobolevToCompletedTensorOneZero`). So for every `w` the
pair `(Φ₁ w, Φ₂ w)` lies in `(H¹(M; V) ⊗̂ H⁰(N; W)) × (H⁰(M; V) ⊗̂ H¹(N; W))`, its components agree
in `H⁰(M; V) ⊗̂ H⁰(N; W)`, and `w ↦ (‖Φ₁ w‖² + ‖Φ₂ w‖²) ^ (1 / 2)` is a norm equivalent to the `H¹`
norm. This file works with the chart spaces `H⁰` throughout: it does not identify them with `L²`
spaces, does not form the intersection `(H¹ ⊗̂ L²) ∩ (L² ⊗̂ H¹)` that is the domain of an external
product `D_P ⊗ 1 + Γ ⊗ D_Q` of first order elliptic operators, and does not address whether every
element of that intersection comes from `H¹(M × N; V ⊠ W)`.

This is the chart counterpart of
`CovariantDerivative.SobolevH1.mem_range_rTensorCompletion_of_mem_range_toLp` and
`CovariantDerivative.SobolevH1.mem_range_lTensorCompletion_of_mem_range_toLp`, which concern the
Sobolev spaces defined by metric connections on real bundles, with the real Hilbert tensor product
and the Riemannian volume. Here the bundles are complex and `V ⊠ W` has the fibres
`V x ⊗[ℂ] W y`, and no connection or measure is involved.

## The argument

The smooth sections with pure tensor values span a dense subspace of `H¹(M × N; V ⊠ W)`
(`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`). On their finite sums
`w = ∑ₐ uₐ ⊠ vₐ` the norm identity is
`TauCeti.norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul`, read in the
Sobolev spaces of the factors through their isometric inclusions in the Hilbert sums of the chart
readings (`TensorProduct.norm_map`). It shows that `∑ₐ uₐ ⊗ vₐ` depends only on `w`, not on how
`w` is written as such a sum, and is bounded by `2 ‖w‖_{H¹}`, so `w ↦ ∑ₐ uₐ ⊗ vₐ` extends by
continuity (`LinearMap.extendOfNorm`). Formally, both are defined on the finitely supported
combinations of the triples `(σ, u, v)` with `σ (x, y) = u x ⊗ v y`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the external product of elliptic operators on `V ⊠ W` over `M × N`).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces).
-/

public section

noncomputable section

open Bundle Set TauCeti UniformSpace
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, AddCommGroup (W y)]
  [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)] [∀ y, TopologicalSpace (W y)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]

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

/-! ### The generating combinations -/

/-- `LinearMap.extendOfNorm` into the completed tensor product of two inner product spaces. It is
stated for arbitrary inner product spaces because, for the tensor products of the Sobolev spaces
below, instance search times out on the bounded scalar action that `LinearMap.extendOfNorm` needs,
while for arbitrary inner product spaces it finds it at once. -/
private def extendOfNormCompletion {𝕜 D X E E' : Type*} [RCLike 𝕜] [AddCommGroup D] [Module 𝕜 D]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] (f : D →ₗ[𝕜] Completion (E ⊗[𝕜] E'))
    (g : D →ₗ[𝕜] X) : X →L[𝕜] Completion (E ⊗[𝕜] E') :=
  f.extendOfNorm g

private theorem extendOfNormCompletion_eq {𝕜 D X E E' : Type*} [RCLike 𝕜] [AddCommGroup D]
    [Module 𝕜 D] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    {f : D →ₗ[𝕜] Completion (E ⊗[𝕜] E')} {g : D →ₗ[𝕜] X} (hg : DenseRange g)
    (hf : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖g x‖) (x : D) :
    extendOfNormCompletion f g (g x) = f x :=
  LinearMap.extendOfNorm_eq hg hf x

/-- The combinations `∑ c_q x_q ⊗ y_q` in the completed tensor product of two inner product spaces,
of finitely supported coefficients `c`. Its target is formed with the module structures
underlying the inner product spaces, the form in which the norm of the tensor product, and the
amplifications `ContinuousLinearMap.rTensorCompletion`, apply to the Sobolev spaces below. -/
private def tensorCombination {𝕜 ι E E' : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] (x : ι → E)
    (y : ι → E') : (ι →₀ 𝕜) →ₗ[𝕜] Completion (E ⊗[𝕜] E') :=
  Finsupp.linearCombination 𝕜 fun q ↦ TensorProduct.tmulCLM 𝕜 E E' (x q) (y q)

private theorem tensorCombination_apply {𝕜 ι E E' : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] (x : ι → E)
    (y : ι → E') (c : ι →₀ 𝕜) :
    tensorCombination x y c = ((∑ q ∈ c.support, (c q • x q) ⊗ₜ[𝕜] y q : E ⊗[𝕜] E') :
      Completion (E ⊗[𝕜] E')) := by
  simp only [tensorCombination, Finsupp.linearCombination_apply, Finsupp.sum,
    TensorProduct.tmulCLM_apply, ← Completion.coe_smul, ← TensorProduct.smul_tmul']
  exact (map_sum (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E ⊗[𝕜] E')) _ _).symm

private theorem rTensorCompletion_tensorCombination {𝕜 ι E E' E₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] (f : E →L[𝕜] E₂)
    (x : ι → E) (y : ι → E') (c : ι →₀ 𝕜) :
    f.rTensorCompletion E' (tensorCombination x y c) = tensorCombination (fun q ↦ f (x q)) y c := by
  simp [tensorCombination_apply, map_sum]

private theorem lTensorCompletion_tensorCombination {𝕜 ι E E' E₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] (g : E' →L[𝕜] E₂)
    (x : ι → E) (y : ι → E') (c : ι →₀ 𝕜) :
    g.lTensorCompletion E (tensorCombination x y c) = tensorCombination x (fun q ↦ g (y q)) c := by
  simp [tensorCombination_apply, map_sum]

variable (n m F V G W) in
/-- The triples `(σ, u, v)` of smooth sections of `V ⊠ W`, `V` and `W` with
`σ (x, y) = u x ⊗ v y`. -/
private abbrev Triple :=
  {q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯ ×
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ //
    ∀ p, q.1 p = (q.2.1 p.1 ⊗ₜ[ℂ] q.2.2 p.2 : ExternalTensor ℂ V W p)}

/-- The combination `∑ c_q σ_q` of the sections of `V ⊠ W` of finitely many triples, read in
`H^s(M × N; V ⊠ W)` with the product data. -/
private def tripleSobolev (s : ℝ) :
    (Triple n m F V G W →₀ ℂ) →ₗ[ℂ] sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') s :=
  toSectionChartSobolevSpace _ _ _ _ _ _ s ∘ₗ Finsupp.linearCombination ℂ fun q ↦ q.val.1

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
private theorem tripleSobolev_apply (s : ℝ) (c : Triple n m F V G W →₀ ℂ) :
    tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' s c =
      toSectionChartSobolevSpace _ _ _ _ _ _ s (Finsupp.linearCombination ℂ (fun q ↦ q.val.1) c) :=
  rfl

/-- The combination `∑ c_q u_q ⊗ v_q` of the factors of finitely many triples, in
`H^s(M; V) ⊗̂ H^r(N; W)`. -/
private def tripleTensor (s r : ℝ) :=
  tensorCombination (𝕜 := ℂ) (fun q : Triple n m F V G W ↦
      toSectionChartSobolevSpace he ψ t ρ hρ b s q.val.2.1)
    fun q ↦ toSectionChartSobolevSpace he' φ t' χ hχ b' r q.val.2.2

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + m))] in
/-- The norm of `∑ c_q u_q ⊗ v_q` in `H^s(M; V) ⊗̂ H^r(N; W)` is its norm in the tensor product of
the Hilbert sums of the chart readings. -/
private theorem norm_tripleTensor (s r : ℝ) (c : Triple n m F V G W →₀ ℂ) :
    ‖tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' s r c‖ =
      ‖∑ q ∈ c.support, sectionChartReading he ψ t ρ hρ b s (c q • q.val.2.1) ⊗ₜ[ℂ]
        sectionChartReading he' φ t' χ hχ b' r q.val.2.2‖ := by
  rw [tripleTensor, tensorCombination_apply, Completion.norm_coe,
    ← TensorProduct.norm_map (sectionChartSobolevSpace he ψ t ρ hρ b s).subtypeₗᵢ
      (sectionChartSobolevSpace he' φ t' χ hχ b' r).subtypeₗᵢ, map_sum]
  simp only [TensorProduct.map_tmul, LinearIsometry.coe_toLinearMap, Submodule.coe_subtypeₗᵢ,
    Submodule.subtype_apply, LinearMap.coe_toRangeClosure, map_smul]

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- **The norm identity on the generating combinations.** For `w = ∑ c_q σ_q`,
`‖∑ c_q u_q ⊗ v_q‖²_{H¹ ⊗ H⁰} + ‖∑ c_q u_q ⊗ v_q‖²_{H⁰ ⊗ H¹} = ‖w‖²_{H¹} + ‖w‖²_{H⁰}`. -/
private theorem norm_tripleTensor_sq_add_norm_tripleTensor_sq (c : Triple n m F V G W →₀ ℂ) :
    ‖tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 1 0 c‖ ^ 2 +
        ‖tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 0 1 c‖ ^ 2 =
      ‖tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 c‖ ^ 2 +
        ‖tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 0 c‖ ^ 2 := by
  simp only [norm_tripleTensor, tripleSobolev_apply, LinearMap.norm_toRangeClosure,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine (norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul he ψ t ρ hρ b
    he' φ t' χ hχ b' c.support (fun q ↦ c q • q.val.2.1) (fun q ↦ q.val.2.2) (fun q ↦ c q • q.val.1)
    fun q _ p ↦ ?_).symm
  rw [ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, q.property p,
    ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, ExternalTensor.smul_tmul']

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The bound `‖∑ c_q u_q ⊗ v_q‖ ≤ 2 ‖∑ c_q σ_q‖_{H¹}` in either partial Sobolev space. -/
private theorem norm_tripleTensor_le (c : Triple n m F V G W →₀ ℂ) :
    ‖tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 1 0 c‖ ≤
        2 * ‖tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 c‖ ∧
      ‖tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 0 1 c‖ ≤
        2 * ‖tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 c‖ := by
  have h := norm_tripleTensor_sq_add_norm_tripleTensor_sq he ψ t ρ hρ b he' φ t' χ hχ b' c
  -- The `H⁰` norm of a combination is at most its `H¹` norm.
  have h0 : ‖tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 0 c‖ ≤
      ‖tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 c‖ := by
    simp only [tripleSobolev_apply, LinearMap.norm_toRangeClosure]
    exact norm_sectionChartReading_le_of_le _ _ _ _ _ _ zero_le_one _
  replace h0 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have h1 := sq_nonneg ‖tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 c‖
  have ha := sq_nonneg ‖tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 1 0 c‖
  have hb := sq_nonneg ‖tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 0 1 c‖
  constructor <;>
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow]
    linarith

/-- The generating combinations are dense in `H^s(M × N; V ⊠ W)`. -/
private theorem denseRange_tripleSobolev (s : ℝ) :
    DenseRange (tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' s) := by
  have h := dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') s
  -- The sections of the triples are exactly the sections with pure tensor values.
  have hS : Set.range (fun q : Triple n m F V G W ↦ q.val.1) =
      {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
        ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)} := by
    ext σ
    exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ ⟨q.val.2.1, q.val.2.2, q.property⟩,
      fun ⟨u, v, huv⟩ ↦ ⟨⟨(σ, u, v), huv⟩, rfl⟩⟩
  rw [DenseRange, ← LinearMap.coe_range, tripleSobolev, LinearMap.range_comp,
    Finsupp.range_linearCombination, Submodule.map_span, hS]
  exact h

/-! ### The two partial Sobolev components -/

/-- The component `H¹(M × N; V ⊠ W) → H¹(M; V) ⊗̂ H⁰(N; W)`: the continuous linear map sending a
smooth section with pure tensor values `(x, y) ↦ u x ⊗ v y` to `u ⊗ v`
(`TauCeti.sectionChartSobolevToCompletedTensorOneZero_toSectionChartSobolevSpace`). -/
def sectionChartSobolevToCompletedTensorOneZero :=
  -- The type is inferred: written out, the tensor product of the Sobolev spaces would be formed
  -- with their submodule structures, for which instance search does not find its norm.
  extendOfNormCompletion (tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 1 0)
    (tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1)

/-- The component `H¹(M × N; V ⊠ W) → H⁰(M; V) ⊗̂ H¹(N; W)`: the continuous linear map sending a
smooth section with pure tensor values `(x, y) ↦ u x ⊗ v y` to `u ⊗ v`
(`TauCeti.sectionChartSobolevToCompletedTensorZeroOne_toSectionChartSobolevSpace`). -/
def sectionChartSobolevToCompletedTensorZeroOne :=
  -- The type is inferred: written out, the tensor product of the Sobolev spaces would be formed
  -- with their submodule structures, for which instance search does not find its norm.
  extendOfNormCompletion (tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 0 1)
    (tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1)

private theorem sectionChartSobolevToCompletedTensorOneZero_tripleSobolev
    (c : Triple n m F V G W →₀ ℂ) :
    sectionChartSobolevToCompletedTensorOneZero he ψ t ρ hρ b he' φ t' χ hχ b'
        (tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 c) =
      tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 1 0 c :=
  extendOfNormCompletion_eq (denseRange_tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1)
    ⟨2, fun c ↦ (norm_tripleTensor_le he ψ t ρ hρ b he' φ t' χ hχ b' c).1⟩ c

private theorem sectionChartSobolevToCompletedTensorZeroOne_tripleSobolev
    (c : Triple n m F V G W →₀ ℂ) :
    sectionChartSobolevToCompletedTensorZeroOne he ψ t ρ hρ b he' φ t' χ hχ b'
        (tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 c) =
      tripleTensor he ψ t ρ hρ b he' φ t' χ hχ b' 0 1 c :=
  extendOfNormCompletion_eq (denseRange_tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1)
    ⟨2, fun c ↦ (norm_tripleTensor_le he ψ t ρ hρ b he' φ t' χ hχ b' c).2⟩ c

/-- **`Φ₁` on external tensor products.** The component
`H¹(M × N; V ⊠ W) → H¹(M; V) ⊗̂ H⁰(N; W)` sends a smooth section `σ` with pure tensor values
`σ (x, y) = u x ⊗ v y` to `u ⊗ v`. -/
theorem sectionChartSobolevToCompletedTensorOneZero_toSectionChartSobolevSpace
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    (hσ : ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) :
    sectionChartSobolevToCompletedTensorOneZero he ψ t ρ hρ b he' φ t' χ hχ b'
        (toSectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1 σ) =
      (TensorProduct.mkL ℂ _ _ (toSectionChartSobolevSpace he ψ t ρ hρ b 1 u)
        (toSectionChartSobolevSpace he' φ t' χ hχ b' 0 v) : Completion _) := by
  -- `σ` is the generating combination of the single triple `(σ, u, v)`.
  have h : tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 (Finsupp.single ⟨(σ, u, v), hσ⟩ 1) =
      toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ := by
    rw [tripleSobolev_apply, Finsupp.linearCombination_single, one_smul]
  rw [← h, sectionChartSobolevToCompletedTensorOneZero_tripleSobolev]
  rw [tripleTensor, tensorCombination, Finsupp.linearCombination_single, one_smul,
    TensorProduct.tmulCLM_apply, TensorProduct.mkL_apply_apply]

/-- **`Φ₂` on external tensor products.** The component
`H¹(M × N; V ⊠ W) → H⁰(M; V) ⊗̂ H¹(N; W)` sends a smooth section `σ` with pure tensor values
`σ (x, y) = u x ⊗ v y` to `u ⊗ v`. -/
theorem sectionChartSobolevToCompletedTensorZeroOne_toSectionChartSobolevSpace
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    (hσ : ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) :
    sectionChartSobolevToCompletedTensorZeroOne he ψ t ρ hρ b he' φ t' χ hχ b'
        (toSectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1 σ) =
      (TensorProduct.mkL ℂ _ _ (toSectionChartSobolevSpace he ψ t ρ hρ b 0 u)
        (toSectionChartSobolevSpace he' φ t' χ hχ b' 1 v) : Completion _) := by
  -- `σ` is the generating combination of the single triple `(σ, u, v)`.
  have h : tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 (Finsupp.single ⟨(σ, u, v), hσ⟩ 1) =
      toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ := by
    rw [tripleSobolev_apply, Finsupp.linearCombination_single, one_smul]
  rw [← h, sectionChartSobolevToCompletedTensorZeroOne_tripleSobolev]
  rw [tripleTensor, tensorCombination, Finsupp.linearCombination_single, one_smul,
    TensorProduct.tmulCLM_apply, TensorProduct.mkL_apply_apply]

/-! ### The norm of `H¹(M × N; V ⊠ W)` -/

/-- **The `H¹` norm of a product through the partial Sobolev spaces.** For every `w` in
`H¹(M × N; V ⊠ W)`,

`‖Φ₁ w‖²_{H¹(M) ⊗̂ H⁰(N)} + ‖Φ₂ w‖²_{H⁰(M) ⊗̂ H¹(N)} = ‖w‖²_{H¹} + ‖w‖²_{H⁰}`,

where `Φ₁`, `Φ₂` are `TauCeti.sectionChartSobolevToCompletedTensorOneZero` and
`TauCeti.sectionChartSobolevToCompletedTensorZeroOne`, and `w` is read in `H⁰` through the inclusion
`H¹ ⊆ H⁰`. -/
theorem norm_sectionChartSobolevToCompletedTensorOneZero_sq_add_norm_sq
    (w : sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1) :
    ‖sectionChartSobolevToCompletedTensorOneZero he ψ t ρ hρ b he' φ t' χ hχ b' w‖ ^ 2 +
        ‖sectionChartSobolevToCompletedTensorZeroOne he ψ t ρ hρ b he' φ t' χ hχ b' w‖ ^ 2 =
      ‖w‖ ^ 2 + ‖sectionChartSobolevInclusion (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') zero_le_one w‖ ^ 2 := by
  refine (denseRange_tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun c ↦ ?_
  -- The inclusion `H¹ ⊆ H⁰` sends a combination read in `H¹` to the same combination read in `H⁰`.
  have h : sectionChartSobolevInclusion _ _ _ _ _ _ zero_le_one
      (tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1 c) =
        tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 0 c := by
    rw [tripleSobolev_apply, tripleSobolev_apply]
    exact LinearMap.rangeClosureMap_toRangeClosure _ _
  rw [sectionChartSobolevToCompletedTensorOneZero_tripleSobolev,
    sectionChartSobolevToCompletedTensorZeroOne_tripleSobolev, h]
  exact norm_tripleTensor_sq_add_norm_tripleTensor_sq he ψ t ρ hρ b he' φ t' χ hχ b' c

/-- **Equivalence of norms.** The norm of `H¹(M × N; V ⊠ W)` is equivalent to
`w ↦ (‖Φ₁ w‖² + ‖Φ₂ w‖²) ^ (1 / 2)`:
`‖w‖²_{H¹} ≤ ‖Φ₁ w‖² + ‖Φ₂ w‖² ≤ 2 ‖w‖²_{H¹}`. -/
theorem norm_sq_le_norm_sectionChartSobolevToCompletedTensorOneZero_sq_add_norm_sq_and_le
    (w : sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1) :
    ‖w‖ ^ 2 ≤
        ‖sectionChartSobolevToCompletedTensorOneZero he ψ t ρ hρ b he' φ t' χ hχ b' w‖ ^ 2 +
          ‖sectionChartSobolevToCompletedTensorZeroOne he ψ t ρ hρ b he' φ t' χ hχ b' w‖ ^ 2 ∧
      ‖sectionChartSobolevToCompletedTensorOneZero he ψ t ρ hρ b he' φ t' χ hχ b' w‖ ^ 2 +
          ‖sectionChartSobolevToCompletedTensorZeroOne he ψ t ρ hρ b he' φ t' χ hχ b' w‖ ^ 2 ≤
        2 * ‖w‖ ^ 2 := by
  rw [norm_sectionChartSobolevToCompletedTensorOneZero_sq_add_norm_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sectionChartSobolevInclusion_apply_le _ _ _ _ _ _ zero_le_one w) 2
  exact ⟨le_add_of_nonneg_right (sq_nonneg _), by linarith⟩

/-- **The two components agree in `H⁰(M; V) ⊗̂ H⁰(N; W)`.** After the inclusions `H¹ ⊆ H⁰` of the
factors, `Φ₁ w` and `Φ₂ w` are the same element of `H⁰(M; V) ⊗̂ H⁰(N; W)`. -/
theorem rTensorCompletion_sectionChartSobolevToCompletedTensorOneZero
    (w : sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1) :
    (sectionChartSobolevInclusion he ψ t ρ hρ b zero_le_one).rTensorCompletion
        (sectionChartSobolevSpace he' φ t' χ hχ b' 0)
        (sectionChartSobolevToCompletedTensorOneZero he ψ t ρ hρ b he' φ t' χ hχ b' w) =
      (sectionChartSobolevInclusion he' φ t' χ hχ b' zero_le_one).lTensorCompletion
        (sectionChartSobolevSpace he ψ t ρ hρ b 0)
        (sectionChartSobolevToCompletedTensorZeroOne he ψ t ρ hρ b he' φ t' χ hχ b' w) := by
  refine (denseRange_tripleSobolev he ψ t ρ hρ b he' φ t' χ hχ b' 1).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun c ↦ ?_
  rw [sectionChartSobolevToCompletedTensorOneZero_tripleSobolev,
    sectionChartSobolevToCompletedTensorZeroOne_tripleSobolev, tripleTensor, tripleTensor,
    rTensorCompletion_tensorCombination, lTensorCompletion_tensorCombination]
  simp only [LinearMap.rangeClosureMap_toRangeClosure]

end TauCeti
