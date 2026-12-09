/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor.Density

/-!
# `H¹(V ⊠ W)` is the intersection of `H¹(V) ⊗̂ L²(W)` and `L²(V) ⊗̂ H¹(W)`

Let `M` and `N` be closed manifolds with smooth Riemannian metrics, give `M × N` the product
metric, and let `∇¹` and `∇²` be smooth metric connections on vector bundles `V → M` and `W → N`
with smooth fibre metrics. The space `L²(V ⊠ W)` of the external tensor product is the completed
Hilbert tensor product `L²(V) ⊗̂ L²(W)`, through the unitary `U` sending `s ⊗ t` to
`(x, y) ↦ s x ⊗ t y` (`TauCeti.LpSection.completedTensorProdEquiv`, transported to the Riemannian
volume of `M × N` along `TauCeti.riemannianVolume_prod`). Inside `L²(V) ⊗̂ L²(W)` lie the images
of the amplifications `J₁ ⊗ 1` and `1 ⊗ J₂` of the value maps `J : H¹ → L²` of the factors
(`ContinuousLinearMap.rTensorCompletion`, `ContinuousLinearMap.lTensorCompletion`): the sections
with one covariant derivative along `M`, respectively along `N`.

This file shows that the Sobolev space `H¹(V ⊠ W)` of the external tensor product connection
`∇¹ ⊠ ∇²` is the intersection of these two images,

`U f ∈ H¹(V ⊠ W) ↔ f ∈ H¹(V) ⊗̂ L²(W) ∧ f ∈ L²(V) ⊗̂ H¹(W)`

(`CovariantDerivative.SobolevH1.castₗᵢ_completedTensorProdEquiv_mem_range_toLp_iff`), with the norm
identity

`‖w‖²_{H¹(V ⊠ W)} + ‖w‖²_{L²} = ‖x‖²_{H¹(V) ⊗̂ L²(W)} + ‖y‖²_{L²(V) ⊗̂ H¹(W)}`

for the representatives `x` and `y` of `w` in the two tensor products
(`CovariantDerivative.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq`). Since
`‖[w]‖_{L²} ≤ ‖w‖_{H¹}` (`CovariantDerivative.SobolevH1.norm_toLp_le`), the norm of `H¹(V ⊠ W)`
and the norm `(‖x‖² + ‖y‖²)^{1/2}` of the intersection are equivalent, within a factor of `√2`.
For amplifications `D_P ⊗ 1` and `1 ⊗ D_Q` of first order elliptic operators on the two factors,
whose graph spaces are `H¹`, the intersection is their common domain, the domain of the external
product `D_P ⊗ 1 + Γ ⊗ D_Q`. This is the bundle form of
`TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff` and
`TauCeti.Manifold.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq` for functions.

The inclusion of `H¹(V ⊠ W)` in the intersection is
`CovariantDerivative.SobolevH1.mem_range_rTensorCompletion_of_mem_range_toLp` and
`CovariantDerivative.SobolevH1.mem_range_lTensorCompletion_of_mem_range_toLp`. This file proves the
converse, with the norm identity
(`CovariantDerivative.SobolevH1.exists_toLp_eq_and_norm_sq_add_norm_toLp_sq_eq`), and the norm
identity then holds for every `w`, since the value map of `H¹(V ⊠ W)` is injective for the metric
connection `∇¹ ⊠ ∇²`.

## The argument

Choose weak eigensections `u i ∈ H¹(V)` and `v j ∈ H¹(W)` of the rough Laplacians, with
eigenvalues `μ i, ν j ≥ 0`, whose values form Hilbert bases `b` of `L²(V)` and `b'` of `L²(W)`
(`CovariantDerivative.SobolevH1.exists_hilbertBasis_roughLaplacian_apply_eq_smul`). In the
coordinates `a i j = ⟪b i ⊗ b' j, f⟫`, the hypotheses on `f` say that `∑ (μ i + 1) (a i j)²` and
`∑ (ν j + 1) (a i j)²` are finite, with sums `‖x‖²` and `‖y‖²`
(`ContinuousLinearMap.hasSum_mul_inner_sq_rTensorCompletion`,
`ContinuousLinearMap.hasSum_mul_inner_sq_lTensorCompletion`). The external tensor products
`u i ⊗ v j ∈ H¹(V ⊠ W)` (`CovariantDerivative.SobolevH1.externalTensor`) have the values
`U (b i ⊗ b' j)`, and by the inner product identity for pure tensors
(`CovariantDerivative.SobolevH1.inner_externalTensor_add_inner_toLp`) they are orthogonal in
`H¹(V ⊠ W)`, with squared norms `μ i + ν j + 1`. So the expansion `w = ∑ a i j (u i ⊗ v j)`
converges in `H¹(V ⊠ W)` exactly because `∑ (μ i + ν j + 1) (a i j)²` is finite, its value is
`U f`, and its squared norm is that sum, which is `‖x‖² + ‖y‖² - ‖f‖²`.

## Main results

* `CovariantDerivative.SobolevH1.castₗᵢ_completedTensorProdEquiv_mem_range_toLp_iff`: `H¹(V ⊠ W)`
  is the intersection of `H¹(V) ⊗̂ L²(W)` and `L²(V) ⊗̂ H¹(W)` inside
  `L²(V ⊠ W) = L²(V) ⊗̂ L²(W)`.
* `CovariantDerivative.SobolevH1.exists_toLp_eq_and_norm_sq_add_norm_toLp_sq_eq`: a common element
  of the two tensor products is the value of an element of `H¹(V ⊠ W)`, with the norm identity.
* `CovariantDerivative.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq`: the norm of
  `H¹(V ⊠ W)` in terms of the norms of the two tensor products.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces), and §VIII.10 (tensor products of
  operators).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators).
-/

public section

open Bundle MeasureTheory UniformSpace TensorProduct TauCeti TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [J.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [∀ y, FiniteDimensional ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  {cov₁ : CovariantDerivative I F V} {cov₂ : CovariantDerivative J G W}

namespace SobolevH1

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [IsManifold J ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [SecondCountableTopology N] [IsContMDiffRiemannianBundle J ∞ EN (fun y : N ↦ TangentSpace J y)]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [IsContinuousRiemannianBundle F V]
  [ContMDiffVectorBundle ∞ G W J] [IsContMDiffRiemannianBundle J ∞ G W]
  [IsContinuousRiemannianBundle G W]
  [IsContinuousRiemannianBundle (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W)]
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- A smooth metric on the tangent bundle of `M` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTensorIntersectionLeft :
    IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := EM) (V := fun x : M ↦ TangentSpace I x)

/-- A smooth metric on the tangent bundle of `N` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTensorIntersectionRight :
    IsContinuousRiemannianBundle EN (fun y : N ↦ TangentSpace J y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
    (F := EN) (V := fun y : N ↦ TangentSpace J y)

section Eigenbasis

variable {ι κ : Type*} (b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M)))
  (b' : HilbertBasis κ ℝ (LpSection ℝ G W 2 (riemannianVolume J N))) {u : ι → cov₁.SobolevH1}
  {v : κ → cov₂.SobolevH1} {μ : ι → ℝ} {ν : κ → ℝ} (hJu : ∀ i, toLp cov₁ (u i) = b i)
  (hJv : ∀ j, toLp cov₂ (v j) = b' j)
  (hu : ∀ i z, ⟪u i, z⟫_ℝ = (μ i + 1) * ⟪b i, toLp cov₁ z⟫_ℝ)
  (hv : ∀ j z, ⟪v j, z⟫_ℝ = (ν j + 1) * ⟪b' j, toLp cov₂ z⟫_ℝ)
include hJu hJv hu hv

omit [I.Boundaryless] [J.Boundaryless] in
/-- External tensor products of eigensections `u i ⊗ v j` whose values form Hilbert bases are
orthogonal in `H¹(V ⊠ W)`, with squared norms `μ i + ν j + 1`. -/
private theorem inner_externalTensor_eq_ite [DecidableEq ι] [DecidableEq κ] (p q : ι × κ) :
    ⟪externalTensor cov₁ cov₂ (u p.1) (v p.2), externalTensor cov₁ cov₂ (u q.1) (v q.2)⟫_ℝ =
      if p = q then μ p.1 + ν p.2 + 1 else 0 := by
  have h := inner_externalTensor_add_inner_toLp cov₁ cov₂ (u p.1) (u q.1) (v p.2) (v q.2)
  rw [inner_toLp_externalTensor, hu, hv] at h
  simp only [hJu, hJv] at h
  rw [show ⟪externalTensor cov₁ cov₂ (u p.1) (v p.2), externalTensor cov₁ cov₂ (u q.1) (v q.2)⟫_ℝ =
      (μ p.1 + ν p.2 + 1) * (⟪b p.1, b q.1⟫_ℝ * ⟪b' p.2, b' q.2⟫_ℝ) by linear_combination h,
    orthonormal_iff_ite.1 b.orthonormal, orthonormal_iff_ite.1 b'.orthonormal]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp only [hpq, ite_false]
    rcases not_and_or.1 (fun h ↦ hpq (Prod.ext h.1 h.2) : ¬(p.1 = q.1 ∧ p.2 = q.2)) with h | h
    · simp [h]
    · simp [h]

omit [I.Boundaryless] [J.Boundaryless] in
/-- If `∑ (μ i + ν j + 1) c (i, j)² < ∞`, the expansion `∑ c (i, j) (u i ⊗ v j)` in external tensor
products of eigensections whose values form Hilbert bases converges in `H¹(V ⊠ W)`, to an element
of squared norm `∑ (μ i + ν j + 1) c (i, j)²`. -/
private theorem exists_hasSum_smul_externalTensor (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    {c : ι × κ → ℝ} (hc : Summable fun p ↦ (μ p.1 + ν p.2 + 1) * c p ^ 2) :
    ∃ w, HasSum (fun p ↦ c p • externalTensor cov₁ cov₂ (u p.1) (v p.2)) w ∧
      HasSum (fun p ↦ (μ p.1 + ν p.2 + 1) * c p ^ 2) (‖w‖ ^ 2) := by
  classical
  set T : ι × κ → (cov₁.externalTensor cov₂).SobolevH1 := fun p ↦
    externalTensor cov₁ cov₂ (u p.1) (v p.2)
  set k : ι × κ → ℝ := fun p ↦ μ p.1 + ν p.2 + 1
  have hk (p : ι × κ) : 0 < k p := by have := hμ p.1; have := hν p.2; positivity
  have hTT (p q : ι × κ) : ⟪T p, T q⟫_ℝ = if p = q then k p else 0 :=
    inner_externalTensor_eq_ite b b' hJu hJv hu hv p q
  -- The normalized family `T p / √(k p)` is orthonormal, so the expansion converges.
  have he : Orthonormal ℝ fun p ↦ (√(k p))⁻¹ • T p := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [real_inner_smul_left, real_inner_smul_right, hTT]
    split_ifs with h
    · subst h
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hk _).le, inv_mul_cancel₀ (hk _).ne']
    · simp
  have hs : Summable fun p ↦ c p • T p := by
    refine ((he.orthogonalFamily.summable_iff_norm_sq_summable fun p ↦ √(k p) * c p).2 ?_).congr
      fun p ↦ ?_
    · simpa only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hk _).le] using hc
    · have := (Real.sqrt_pos.2 (hk p)).ne'
      rw [LinearIsometry.toSpanSingleton_apply, smul_smul]
      congr 1
      field_simp
  refine ⟨_, hs.hasSum, ?_⟩
  -- Its energy is `∑ k p (c p)²`, since `⟪T q, w⟫ = c q k q`.
  have hTw (q : ι × κ) : ⟪T q, ∑' p, c p • T p⟫_ℝ = c q * k q := by
    have h := hs.hasSum.mapL (innerSL ℝ (T q))
    simp only [map_smul, innerSL_apply_apply, smul_eq_mul] at h
    rw [h.unique (hasSum_single q fun p hp ↦ by simp [hTT, Ne.symm hp]), hTT]
    simp
  have h := hs.hasSum.mapL (innerSL ℝ (∑' p, c p • T p))
  simp only [map_smul, innerSL_apply_apply, smul_eq_mul] at h
  rw [real_inner_self_eq_norm_sq] at h
  convert h using 2 with p
  rw [real_inner_comm, hTw]
  ring

end Eigenbasis

/-- **`H¹(V ⊠ W)` contains the intersection of `H¹(V) ⊗̂ L²(W)` and `L²(V) ⊗̂ H¹(W)`, with the
norm identity.** Let `∇¹` and `∇²` be metric connections on bundles over closed manifolds, and
identify `L²(V ⊠ W)` with `L²(V) ⊗̂ L²(W)` through the unitary `U` sending `s ⊗ t` to
`(x, y) ↦ s x ⊗ t y`. If `x ∈ H¹(V) ⊗̂ L²(W)` and `y ∈ L²(V) ⊗̂ H¹(W)` have the same image `f` in
`L²(V) ⊗̂ L²(W)` under the amplifications of the value maps, then `U f` is the value of some
`w ∈ H¹(V ⊠ W)`, for the external tensor product connection, and
`‖w‖²_{H¹} + ‖w‖²_{L²} = ‖x‖² + ‖y‖²`. -/
theorem exists_toLp_eq_and_norm_sq_add_norm_toLp_sq_eq (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible)
    (x : Completion (cov₁.SobolevH1 ⊗[ℝ] LpSection ℝ G W 2 (riemannianVolume J N)))
    (y : Completion (LpSection ℝ F V 2 (riemannianVolume I M) ⊗[ℝ] cov₂.SobolevH1))
    (hxy : (toLp cov₁).rTensorCompletion _ x = (toLp cov₂).lTensorCompletion _ y) :
    ∃ w : (cov₁.externalTensor cov₂).SobolevH1,
      toLp _ w = LpSection.castₗᵢ riemannianVolume_prod.symm
        (LpSection.completedTensorProdEquiv ((toLp cov₁).rTensorCompletion _ x)) ∧
      ‖w‖ ^ 2 + ‖toLp _ w‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  -- Eigensection expansions of the two factors, and the coordinates `⟪b i ⊗ b' j, f⟫` of `f`.
  obtain ⟨s, b, μ, u, hb, hμ, hJu, hQ, -, -⟩ :=
    exists_hilbertBasis_roughLaplacian_apply_eq_smul hcov₁
  obtain ⟨t, b', ν, v, hb', hν, hJv, hQ', -, -⟩ :=
    exists_hilbertBasis_roughLaplacian_apply_eq_smul hcov₂
  have hJu' (i : s) : toLp cov₁ (u i) = b i := by rw [hJu, hb]
  have hJv' (j : t) : toLp cov₂ (v j) = b' j := by rw [hJv, hb']
  have hu (i : s) (z : cov₁.SobolevH1) : ⟪u i, z⟫_ℝ = (μ i + 1) * ⟪b i, toLp cov₁ z⟫_ℝ := by
    rw [inner_eq_add_one_mul_inner_toLp (hQ i) z, hJu']
  have hv (j : t) (z : cov₂.SobolevH1) : ⟪v j, z⟫_ℝ = (ν j + 1) * ⟪b' j, toLp cov₂ z⟫_ℝ := by
    rw [inner_eq_add_one_mul_inner_toLp (hQ' j) z, hJv']
  set f := (toLp cov₁).rTensorCompletion _ x
  set B := b.tensorProduct b'
  set U := (LpSection.completedTensorProdEquiv (𝕜 := ℝ) (F := F) (V := V) (G := G) (W := W)
    (μ := riemannianVolume I M) (ν := riemannianVolume J N)).trans
    (LpSection.castₗᵢ riemannianVolume_prod.symm)
  -- The weights `μ i + 1`, `ν j + 1` and `μ i + ν j + 1` of the three energy spaces.
  have hx := (toLp cov₁).hasSum_mul_inner_sq_rTensorCompletion b' hJu'
    (fun i z ↦ by rw [hJu', hu]) (toLp_injective hcov₁) x
  have hy := (toLp cov₂).hasSum_mul_inner_sq_lTensorCompletion b hJv'
    (fun j z ↦ by rw [hJv', hv]) (toLp_injective hcov₂) y
  rw [← hxy] at hy
  have hf : HasSum (fun p ↦ ⟪B p, f⟫_ℝ ^ 2) (‖f‖ ^ 2) := by
    simpa only [real_inner_comm f, ← sq, real_inner_self_eq_norm_sq] using
      B.hasSum_inner_mul_inner f f
  have hkf : HasSum (fun p ↦ (μ p.1 + ν p.2 + 1) * ⟪B p, f⟫_ℝ ^ 2)
      (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖f‖ ^ 2) := by
    convert (hx.add hy).sub hf using 2 with p
    ring
  obtain ⟨w, hw, hnorm⟩ := exists_hasSum_smul_externalTensor b b' hJu' hJv' hu hv hμ hν
    hkf.summable
  -- The value of the expansion is the expansion of `U f` in the Hilbert basis `U ∘ B`.
  have hwf : toLp _ w = U f := by
    refine (hw.mapL (toLp _)).unique ?_
    convert U.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (B.hasSum_repr f) using 1
    · funext p
      simp [U, B, toLp_externalTensor_eq_mapₗᵢ_tensorProduct hJu' hJv',
        HilbertBasis.repr_apply_apply]
    · simp
  refine ⟨w, hwf, ?_⟩
  rw [hnorm.unique hkf, hwf, U.norm_map]
  ring

/-- **`H¹(V ⊠ W)` is the intersection of `H¹(V) ⊗̂ L²(W)` and `L²(V) ⊗̂ H¹(W)`.** Let `∇¹`
and `∇²` be smooth metric connections on vector bundles `V → M` and `W → N` with smooth fibre
metrics over closed Riemannian manifolds, and identify `L²(V ⊠ W)` with `L²(V) ⊗̂ L²(W)` through
the unitary `U` sending `s ⊗ t` to `(x, y) ↦ s x ⊗ t y`. Then `U f` is the value of an element of
`H¹(V ⊠ W)`, for the external tensor product connection, if and only if `f` lies both in the range
of the amplification `J₁ ⊗ 1` of the value map of `H¹(V)` and in that of the amplification
`1 ⊗ J₂` of the value map of `H¹(W)`. -/
theorem castₗᵢ_completedTensorProdEquiv_mem_range_toLp_iff (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible)
    {f : Completion (LpSection ℝ F V 2 (riemannianVolume I M) ⊗[ℝ]
      LpSection ℝ G W 2 (riemannianVolume J N))} :
    LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.completedTensorProdEquiv f) ∈
        Set.range (toLp (cov₁.externalTensor cov₂)) ↔
      f ∈ Set.range ((toLp cov₁).rTensorCompletion (LpSection ℝ G W 2 (riemannianVolume J N))) ∧
        f ∈ Set.range
          ((toLp cov₂).lTensorCompletion (LpSection ℝ F V 2 (riemannianVolume I M))) := by
  refine ⟨fun hf ↦ ⟨mem_range_rTensorCompletion_of_mem_range_toLp cov₁ cov₂ hcov₁ hcov₂ hf,
    mem_range_lTensorCompletion_of_mem_range_toLp cov₁ cov₂ hcov₁ hcov₂ hf⟩, ?_⟩
  rintro ⟨⟨x, rfl⟩, y, hy⟩
  obtain ⟨w, hw, -⟩ := exists_toLp_eq_and_norm_sq_add_norm_toLp_sq_eq hcov₁ hcov₂ x y hy.symm
  exact ⟨w, hw⟩

/-- **The norm of `H¹(V ⊠ W)`.** Let `∇¹` and `∇²` be smooth metric connections on vector bundles
`V → M` and `W → N` with smooth fibre metrics over closed Riemannian manifolds, and identify
`L²(V ⊠ W)` with `L²(V) ⊗̂ L²(W)` through the unitary `U` sending `s ⊗ t` to
`(x, y) ↦ s x ⊗ t y`. If `w ∈ H¹(V ⊠ W)`, for the external tensor product connection, has the
representatives `x ∈ H¹(V) ⊗̂ L²(W)` and `y ∈ L²(V) ⊗̂ H¹(W)`, that is, the value of `w` is the
image under `U` of the amplified values of `x` and of `y`, then
`‖w‖²_{H¹} + ‖w‖²_{L²} = ‖x‖² + ‖y‖²`. -/
theorem norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible) (w : (cov₁.externalTensor cov₂).SobolevH1)
    {x : Completion (cov₁.SobolevH1 ⊗[ℝ] LpSection ℝ G W 2 (riemannianVolume J N))}
    {y : Completion (LpSection ℝ F V 2 (riemannianVolume I M) ⊗[ℝ] cov₂.SobolevH1)}
    (hx : LpSection.castₗᵢ riemannianVolume_prod.symm
      (LpSection.completedTensorProdEquiv ((toLp cov₁).rTensorCompletion _ x)) = toLp _ w)
    (hy : LpSection.castₗᵢ riemannianVolume_prod.symm
      (LpSection.completedTensorProdEquiv ((toLp cov₂).lTensorCompletion _ y)) = toLp _ w) :
    ‖w‖ ^ 2 + ‖toLp _ w‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  -- The two representatives have the same value, so they give an element of `H¹(V ⊠ W)` with the
  -- norm identity, which is `w` since the value map is injective.
  obtain ⟨w', hw', hnorm⟩ := exists_toLp_eq_and_norm_sq_add_norm_toLp_sq_eq hcov₁ hcov₂ x y
    (LpSection.completedTensorProdEquiv.injective
      ((LpSection.castₗᵢ riemannianVolume_prod.symm).injective (hx.trans hy.symm)))
  rwa [toLp_injective (hcov₁.externalTensor hcov₂) (hw'.trans hx)] at hnorm

end SobolevH1

end CovariantDerivative
