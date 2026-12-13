/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
import TauCeti.Geometry.Manifold.Riemannian.Prod.Sobolev
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.Multiplication
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Frame
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Density of pure tensors in `H¹` of an external tensor product

Let `M` and `N` be closed manifolds with smooth Riemannian metrics, give `M × N` the product
metric, and let `∇¹` and `∇²` be smooth connections on vector bundles `V → M` and `W → N` with
smooth fibre metrics. The external tensor product `V ⊠ W` over `M × N` carries the connection
`∇¹ ⊠ ∇²` and its Sobolev space `H¹(V ⊠ W)` (`CovariantDerivative.SobolevH1`). This file proves:

* **Pure tensors are dense.** The finite sums of the sections `(x, y) ↦ s x ⊗ t y`, for smooth
  sections `s` of `V` and `t` of `W`, are dense in `H¹(V ⊠ W)`
  (`CovariantDerivative.SobolevH1.dense_span_ofSmooth_externalTensor`).
* **The Leibniz rule for weak solutions.** If `∇*∇ [u] = f` and `∇*∇ [v] = g` weakly, for
  `u ∈ H¹(V)` and `v ∈ H¹(W)`, then `∇*∇ [u ⊗ v] = f ⊗ [v] + [u] ⊗ g` weakly:
  `Q(u ⊗ v, z) = ⟪f ⊗ [v] + [u] ⊗ g, [z]⟫` for every `z ∈ H¹(V ⊠ W)`, where `Q` is the energy
  form and `f ⊗ [v]` the section `(x, y) ↦ f x ⊗ [v] y`
  (`CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_inner`). In particular the external
  tensor product `u ⊗ v` of weak eigensections of `∇*∇` with eigenvalues `μ` and `ν` is a weak
  eigensection of `∇*∇` on `V ⊠ W` with eigenvalue `μ + ν`:
  `Q(u ⊗ v, z) = (μ + ν) ⟪[u ⊗ v], [z]⟫`
  (`CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_add_mul_inner`).
* **`H¹(V ⊠ W)` lies in the intersection of two tensor products.** Identify `L²(V ⊠ W)` with the
  completed Hilbert tensor product `L²(V) ⊗̂ L²(W)` through the unitary `U` sending `s ⊗ t` to
  `(x, y) ↦ s x ⊗ t y` (`TauCeti.LpSection.completedTensorProdEquiv`, read for the Riemannian
  volume of `M × N` along `TauCeti.riemannianVolume_prod`). For metric connections, if `U f` is the
  value of an element of `H¹(V ⊠ W)`, then `f` lies in both completed tensor products
  `H¹(V) ⊗̂ L²(W)` and `L²(V) ⊗̂ H¹(W)`, the images of the amplifications of the value maps
  `H¹ → L²` of the factors (`ContinuousLinearMap.rTensorCompletion`,
  `ContinuousLinearMap.lTensorCompletion`)
  (`CovariantDerivative.SobolevH1.mem_range_rTensorCompletion_of_mem_range_toLp`,
  `CovariantDerivative.SobolevH1.mem_range_lTensorCompletion_of_mem_range_toLp`): a section
  with one covariant derivative on `M × N` has one covariant derivative along `M` and one along
  `N`.

The last statement is one inclusion of the bundle form of
`TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`. The reverse inclusion is the convergence in
`H¹(V ⊠ W)` of the orthogonal expansion `∑ aᵢⱼ uᵢ ⊗ vⱼ` below, which only uses the identities
on pure tensors (`CovariantDerivative.SobolevH1.inner_externalTensor_add_inner_toLp`). The two
together identify `H¹(V ⊠ W)` with the common domain of the amplifications `D_P ⊗ 1` and
`1 ⊗ D_Q` of first order elliptic operators on the two factors, the domain of the external product
`D_P ⊗ 1 + Γ ⊗ D_Q`
(`CovariantDerivative.SobolevH1.castₗᵢ_completedTensorProdEquiv_mem_range_toLp_iff`).

## Density

Pure tensors `sₖ ⊗ tₗ` of finite Parseval frames of `V` and `W` form a Parseval frame of `V ⊠ W`,
so every smooth section is `ζ = ∑ₖₗ fₖₗ (sₖ ⊗ tₗ)` for some smooth coefficients `fₖₗ` on `M × N`
(`TauCeti.exists_forall_eq_sum_smul_externalTensor`). Products `f(x) g(y)` of smooth functions are
dense in `H¹(M × N)` (`TauCeti.Manifold.SobolevH1.dense_span_ofSmooth_comp_fst_mul_comp_snd`),
multiplication by `sₖ ⊗ tₗ` is continuous from `H¹(M × N)` to `H¹(V ⊠ W)`
(`CovariantDerivative.SobolevH1.smulRight`), and `f(x) g(y) (sₖ ⊗ tₗ) = (f sₖ) ⊗ (g tₗ)`
(`ContMDiffSection.smul_externalTensor_smul`). The Leibniz rule follows: the identity holds
against pure tensors by `CovariantDerivative.SobolevH1.energyForm_externalTensor`, hence against
everything.

## The inclusion

Choose weak eigensections `uᵢ` of `∇*∇` on `V` and `vⱼ` on `W`, with eigenvalues `μᵢ, νⱼ ≥ 0`,
whose values form Hilbert bases `b` of `L²(V)` and `b'` of `L²(W)`
(`CovariantDerivative.SobolevH1.exists_hilbertBasis_roughLaplacian_apply_eq_smul`). The tensors
`uᵢ ⊗ vⱼ` are weak eigensections on `V ⊠ W` with eigenvalues `μᵢ + νⱼ`, and their values are the
images under `U` of the product basis `bᵢ ⊗ b'ⱼ`. In the coordinates `aᵢⱼ = ⟪bᵢ ⊗ b'ⱼ, f⟫`, the
three spaces are described by weighted square summability with the weights `μᵢ + νⱼ + 1`,
`μᵢ + 1` and `νⱼ + 1` (`IsCoercive.mem_range_iff_summable_mul_inner_sq`,
`ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable`,
`ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable`), and the first condition implies
the other two (`TauCeti.summable_add_add_one_mul_sq_iff`).

## Main results

* `CovariantDerivative.SobolevH1.dense_span_ofSmooth_externalTensor`: pure tensors of smooth
  sections are dense in `H¹(V ⊠ W)`.
* `CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_inner`: the Leibniz rule for the
  weak rough Laplacian of external tensor products.
* `CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_add_mul_inner`: external tensor
  products of weak eigensections are weak eigensections.
* `CovariantDerivative.SobolevH1.mem_range_rTensorCompletion_of_mem_range_toLp`,
  `CovariantDerivative.SobolevH1.mem_range_lTensorCompletion_of_mem_range_toLp`: `H¹(V ⊠ W)` lies
  in the intersection of `H¹(V) ⊗̂ L²(W)` and `L²(V) ⊗̂ H¹(W)`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces) and §VIII.10 (tensor products of
  operators).
-/

public section

open Bundle MeasureTheory TauCeti TauCeti.Manifold UniformSpace TensorProduct
open scoped ContDiff Manifold InnerProductSpace TauCeti

noncomputable section

namespace CovariantDerivative

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [∀ y, FiniteDimensional ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)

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
  [I.Boundaryless] [J.Boundaryless]

/-- A smooth metric on the tangent bundle of `M` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLeftIntersection :
    IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := EM) (V := fun x : M ↦ TangentSpace I x)

/-- A smooth metric on the tangent bundle of `N` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRightIntersection :
    IsContinuousRiemannianBundle EN (fun y : N ↦ TangentSpace J y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
    (F := EN) (V := fun y : N ↦ TangentSpace J y)

/-! ### Pure tensors are dense -/

omit [IsContinuousRiemannianBundle F V] [IsContinuousRiemannianBundle G W] in
/-- **Pure tensors of smooth sections are dense in `H¹(V ⊠ W)`.** For smooth connections on
vector bundles `V → M` and `W → N` over closed Riemannian manifolds, the finite sums of the
sections `(x, y) ↦ s x ⊗ t y`, for smooth sections `s` of `V` and `t` of `W`, are dense in the
Sobolev space `H¹(V ⊠ W)` of the connection `∇¹ ⊠ ∇²`. -/
theorem dense_span_ofSmooth_externalTensor :
    Dense (Submodule.span ℝ (Set.range fun p : Cₛ^∞⟮I; F, V⟯ × Cₛ^∞⟮J; G, W⟯ ↦
      ofSmooth (cov₁.externalTensor cov₂) (p.1.externalTensor p.2)) :
        Set (cov₁.externalTensor cov₂).SobolevH1) := by
  set S := Submodule.span ℝ (Set.range fun p : Cₛ^∞⟮I; F, V⟯ × Cₛ^∞⟮J; G, W⟯ ↦
    ofSmooth (cov₁.externalTensor cov₂) (p.1.externalTensor p.2))
  -- Multiplying `H¹(M × N)` by a pure tensor lands in the closure of `S`, since products of
  -- smooth functions are dense in `H¹(M × N)` and are sent to pure tensors.
  have hmul (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮J; G, W⟯) (z : Manifold.SobolevH1 (I.prod J) (M × N)) :
      smulRight (cov := cov₁.externalTensor cov₂) (s.externalTensor t) z ∈ closure (S : Set _) := by
    refine map_mem_closure (smulRight (s.externalTensor t)).continuous
      (Manifold.SobolevH1.dense_span_ofSmooth_comp_fst_mul_comp_snd z) fun x hx ↦ ?_
    refine (Submodule.span_le (p := S.comap (smulRight (s.externalTensor t)).toLinearMap)).2 ?_ hx
    rintro _ ⟨⟨f, g⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, smulRight_ofSmooth,
      ← ContMDiffSection.smul_externalTensor_smul]
    exact Submodule.subset_span ⟨(f • s, g • t), rfl⟩
  -- Every smooth section is a finite sum of such products, so lies in the closure of `S`.
  obtain ⟨n₁, n₂, s, t, hst⟩ := exists_forall_eq_sum_smul_externalTensor (I := I) (J := J)
    (F := F) (V := V) (G := G) (W := W)
  refine dense_closure.1 ((denseRange_ofSmooth _).mono ?_)
  rintro _ ⟨ζ, rfl⟩
  obtain ⟨f, rfl⟩ := hst ζ
  rw [← S.topologicalClosure_coe, map_sum]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  rw [← smulRight_ofSmooth]
  exact hmul _ _ _

/-! ### The weak rough Laplacian of external tensor products -/

/-- **The Leibniz rule for the weak rough Laplacian of external tensor products.** If `u ∈ H¹(V)`
and `v ∈ H¹(W)` satisfy `Q(u, u') = ⟪f, [u']⟫` and `Q(v, v') = ⟪g, [v']⟫` for all `u' ∈ H¹(V)`
and `v' ∈ H¹(W)`, where `Q` are the energy forms and `[·]` the values in `L²`, that is
`∇*∇ [u] = f` and `∇*∇ [v] = g` weakly, then

`Q(u ⊗ v, z) = ⟪f ⊗ [v] + [u] ⊗ g, [z]⟫`

for every `z ∈ H¹(V ⊠ W)`, where `f ⊗ [v]` is the section `(x, y) ↦ f x ⊗ [v] y` of `V ⊠ W`
(`TauCeti.LpSection.prodTmul`, transported to the Riemannian volume of `M × N`). -/
theorem energyForm_externalTensor_eq_inner {u : cov₁.SobolevH1} {v : cov₂.SobolevH1}
    {f : LpSection ℝ F V 2 (riemannianVolume I M)} {g : LpSection ℝ G W 2 (riemannianVolume J N)}
    (hu : ∀ u', energyForm u u' = ⟪f, toLp cov₁ u'⟫_ℝ)
    (hv : ∀ v', energyForm v v' = ⟪g, toLp cov₂ v'⟫_ℝ)
    (z : (cov₁.externalTensor cov₂).SobolevH1) :
    energyForm (externalTensor cov₁ cov₂ u v) z =
      ⟪LpSection.castₗᵢ riemannianVolume_prod.symm
        (LpSection.prodTmul f (toLp cov₂ v) + LpSection.prodTmul (toLp cov₁ u) g), toLp _ z⟫_ℝ := by
  -- Both sides are continuous linear in `z`; they agree on the dense span of pure tensors.
  have h := ContinuousLinearMap.ext_on (dense_span_ofSmooth_externalTensor cov₁ cov₂)
    (f := energyForm (externalTensor cov₁ cov₂ u v))
    (g := (innerSL ℝ (LpSection.castₗᵢ riemannianVolume_prod.symm
      (LpSection.prodTmul f (toLp cov₂ v) + LpSection.prodTmul (toLp cov₁ u) g))).comp
        (toLp _)) <| by
    rintro _ ⟨⟨s, t⟩, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [← externalTensor_ofSmooth_ofSmooth, energyForm_externalTensor, hu, hv, toLp_externalTensor,
      LinearIsometryEquiv.inner_map_map, inner_add_left, LpSection.inner_prodTmul,
      LpSection.inner_prodTmul]
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using congrArg (· z) h

/-- **External tensor products of weak eigensections are weak eigensections.** If `u ∈ H¹(V)`
and `v ∈ H¹(W)` satisfy `Q(u, u') = μ ⟪[u], [u']⟫` and `Q(v, v') = ν ⟪[v], [v']⟫` for all
`u' ∈ H¹(V)` and `v' ∈ H¹(W)`, where `Q` are the energy forms and `[·]` the values in `L²`, then
`Q(u ⊗ v, z) = (μ + ν) ⟪[u ⊗ v], [z]⟫` for every `z ∈ H¹(V ⊠ W)`. -/
theorem energyForm_externalTensor_eq_add_mul_inner {u : cov₁.SobolevH1} {v : cov₂.SobolevH1}
    {μ ν : ℝ} (hu : ∀ u', energyForm u u' = μ * ⟪toLp cov₁ u, toLp cov₁ u'⟫_ℝ)
    (hv : ∀ v', energyForm v v' = ν * ⟪toLp cov₂ v, toLp cov₂ v'⟫_ℝ)
    (z : (cov₁.externalTensor cov₂).SobolevH1) :
    energyForm (externalTensor cov₁ cov₂ u v) z =
      (μ + ν) * ⟪toLp _ (externalTensor cov₁ cov₂ u v), toLp _ z⟫_ℝ := by
  rw [energyForm_externalTensor_eq_inner cov₁ cov₂ (f := μ • toLp cov₁ u) (g := ν • toLp cov₂ v)
      (fun u' ↦ by rw [hu, real_inner_smul_left]) (fun v' ↦ by rw [hv, real_inner_smul_left]) z,
    LpSection.prodTmul_smul_left, LpSection.prodTmul_smul_right, ← add_smul, map_smul,
    real_inner_smul_left, toLp_externalTensor]

/-! ### `H¹(V ⊠ W)` lies in the intersection of two tensor products -/

/-- The data of the argument: eigensection bases of the rough Laplacians of the two factors, and
the external tensor products of the eigensections, which are weak eigensections on `V ⊠ W` whose
values are the image of the tensor product basis under `L²(V) ⊗̂ L²(W) ≃ L²(V ⊠ W)`. -/
private theorem exists_eigenbasis_externalTensor (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible) :
    ∃ (ι : Set (LpSection ℝ F V 2 (riemannianVolume I M)))
      (κ : Set (LpSection ℝ G W 2 (riemannianVolume J N)))
      (b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M)))
      (b' : HilbertBasis κ ℝ (LpSection ℝ G W 2 (riemannianVolume J N))) (μ : ι → ℝ) (ν : κ → ℝ)
      (u : ι → cov₁.SobolevH1) (v : κ → cov₂.SobolevH1),
      (∀ i, toLp cov₁ (u i) = b i) ∧
      (∀ i u', ⟪u i, u'⟫_ℝ = (μ i + 1) * ⟪toLp cov₁ (u i), toLp cov₁ u'⟫_ℝ) ∧ (∀ i, 0 ≤ μ i) ∧
      (∀ j, toLp cov₂ (v j) = b' j) ∧
      (∀ j v', ⟪v j, v'⟫_ℝ = (ν j + 1) * ⟪toLp cov₂ (v j), toLp cov₂ v'⟫_ℝ) ∧ (∀ j, 0 ≤ ν j) ∧
      (∀ p : ι × κ, toLp _ (externalTensor cov₁ cov₂ (u p.1) (v p.2)) =
        (b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
          (LpSection.castₗᵢ riemannianVolume_prod.symm)) p) ∧
      ∀ (p : ι × κ) z, ⟪externalTensor cov₁ cov₂ (u p.1) (v p.2), z⟫_ℝ =
        (μ p.1 + ν p.2 + 1) * ⟪toLp _ (externalTensor cov₁ cov₂ (u p.1) (v p.2)), toLp _ z⟫_ℝ := by
  obtain ⟨ι, b, μ, u, hb, hμ₀, hJu, hQu, -, -⟩ :=
    exists_hilbertBasis_roughLaplacian_apply_eq_smul hcov₁
  obtain ⟨κ, b', ν, v, hb', hν₀, hJv, hQv, -, -⟩ :=
    exists_hilbertBasis_roughLaplacian_apply_eq_smul hcov₂
  have hu (i : ι) : toLp cov₁ (u i) = b i := by rw [hJu, hb]
  have hv (j : κ) : toLp cov₂ (v j) = b' j := by rw [hJv, hb']
  refine ⟨ι, κ, b, b', μ, ν, u, v, hu, fun i u' ↦ ?_, hμ₀, hv, fun j v' ↦ ?_, hν₀, fun p ↦ ?_,
    fun p z ↦ ?_⟩
  · linarith [energyForm_apply (u i) u', hQu i u']
  · linarith [energyForm_apply (v j) v', hQv j v']
  · rw [toLp_externalTensor, hu, hv, HilbertBasis.mapₗᵢ_apply, HilbertBasis.tensorProduct_apply',
      LinearIsometryEquiv.trans_apply, LpSection.completedTensorProdEquiv_coe_tmul]
  · linarith [energyForm_apply (externalTensor cov₁ cov₂ (u p.1) (v p.2)) z,
      energyForm_externalTensor_eq_add_mul_inner cov₁ cov₂ (hQu p.1) (hQv p.2) z]

/-- The weights of `H¹(V ⊠ W)` dominate those of `H¹(V) ⊗̂ L²(W)` and of `L²(V) ⊗̂ H¹(W)` in the
product eigenbasis, so if `U f` lies in `H¹(V ⊠ W)` then `f` lies in both tensor products. -/
private theorem mem_range_rTensorCompletion_and_mem_range_lTensorCompletion
    (hcov₁ : cov₁.IsMetricCompatible) (hcov₂ : cov₂.IsMetricCompatible)
    {f : Completion (LpSection ℝ F V 2 (riemannianVolume I M) ⊗[ℝ]
      LpSection ℝ G W 2 (riemannianVolume J N))}
    (hf : LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.completedTensorProdEquiv f) ∈
      Set.range (toLp (cov₁.externalTensor cov₂))) :
    f ∈ Set.range ((toLp cov₁).rTensorCompletion (LpSection ℝ G W 2 (riemannianVolume J N))) ∧
      f ∈ Set.range ((toLp cov₂).lTensorCompletion (LpSection ℝ F V 2 (riemannianVolume I M))) := by
  obtain ⟨ι, κ, b, b', μ, ν, u, v, hu, hμ, hμ₀, hv, hν, hν₀, hw, hwμ⟩ :=
    exists_eigenbasis_externalTensor cov₁ cov₂ hcov₁ hcov₂
  -- All three conditions are weighted square summability of the coordinates `⟪bᵢ ⊗ b'ⱼ, f⟫`,
  -- with the weights `μᵢ + νⱼ + 1`, `μᵢ + 1` and `νⱼ + 1`.
  have h := (isCoercive_innerSL.mem_range_iff_summable_mul_inner_sq
    (fun v w ↦ real_inner_comm w v) hw (fun p z ↦ (innerSL_apply_apply ℝ _ _).trans (hwμ p z))).1 hf
  simp only [HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.inner_map_map] at h
  obtain ⟨h₁, h₂⟩ := (TauCeti.summable_add_add_one_mul_sq_iff hμ₀ hν₀ _).1 h
  exact ⟨(ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable b' hu hμ).2 h₁,
    (ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable b hv hν).2 h₂⟩

/-- **`H¹` of an external tensor product lies in `H¹(V) ⊗̂ L²(W)`.** Let `∇¹` and `∇²` be smooth
metric connections on vector bundles `V → M` and `W → N` with smooth fibre metrics over closed
Riemannian manifolds, and identify `L²(V ⊠ W)` with the completed Hilbert tensor product
`L²(V) ⊗̂ L²(W)` through the unitary `U` sending `s ⊗ t` to `(x, y) ↦ s x ⊗ t y`. If `U f` is the
value of an element of `H¹(V ⊠ W)`, then `f` lies in `H¹(V) ⊗̂ L²(W)`, the image of the
amplification of the value map `H¹(V) → L²(V)`. -/
theorem mem_range_rTensorCompletion_of_mem_range_toLp (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible)
    {f : Completion (LpSection ℝ F V 2 (riemannianVolume I M) ⊗[ℝ]
      LpSection ℝ G W 2 (riemannianVolume J N))}
    (hf : LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.completedTensorProdEquiv f) ∈
      Set.range (toLp (cov₁.externalTensor cov₂))) :
    f ∈ Set.range ((toLp cov₁).rTensorCompletion (LpSection ℝ G W 2 (riemannianVolume J N))) :=
  (mem_range_rTensorCompletion_and_mem_range_lTensorCompletion cov₁ cov₂ hcov₁ hcov₂ hf).1

/-- **`H¹` of an external tensor product lies in `L²(V) ⊗̂ H¹(W)`.** Let `∇¹` and `∇²` be smooth
metric connections on vector bundles `V → M` and `W → N` with smooth fibre metrics over closed
Riemannian manifolds, and identify `L²(V ⊠ W)` with the completed Hilbert tensor product
`L²(V) ⊗̂ L²(W)` through the unitary `U` sending `s ⊗ t` to `(x, y) ↦ s x ⊗ t y`. If `U f` is the
value of an element of `H¹(V ⊠ W)`, then `f` lies in `L²(V) ⊗̂ H¹(W)`, the image of the
amplification of the value map `H¹(W) → L²(W)`. -/
theorem mem_range_lTensorCompletion_of_mem_range_toLp (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible)
    {f : Completion (LpSection ℝ F V 2 (riemannianVolume I M) ⊗[ℝ]
      LpSection ℝ G W 2 (riemannianVolume J N))}
    (hf : LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.completedTensorProdEquiv f) ∈
      Set.range (toLp (cov₁.externalTensor cov₂))) :
    f ∈ Set.range ((toLp cov₂).lTensorCompletion (LpSection ℝ F V 2 (riemannianVolume I M))) :=
  (mem_range_rTensorCompletion_and_mem_range_lTensorCompletion cov₁ cov₂ hcov₁ hcov₂ hf).2

end SobolevH1

end CovariantDerivative
