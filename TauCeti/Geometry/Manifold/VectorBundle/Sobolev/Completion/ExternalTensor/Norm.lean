/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.InnerProductSpace.Euclidean.Prod
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.TensorProduct

/-!
# The `L²` and `H¹` norms of finite sums of external tensor products in product charts

Let `V → M` and `W → N` be smooth complex vector bundles over manifolds modelled on `ℝⁿ` and `ℝᵐ`,
chart `M × N` on `ℝⁿ⁺ᵐ` by products of charts (`TauCeti.prodEuclideanChartedSpace`), and read
sections of the external tensor product `V ⊠ W` with the product data built from chart data of `V`
and `W`: the product charts `eᵢ × e'ⱼ`, the product cutoffs `ψᵢ ⊗ φⱼ`, the trivializations
`tᵢ ⊠ t'ⱼ`, the products `ρᵢ ⊗ χⱼ` and the product basis `b ⊗ b'`. The chart readings
(`TauCeti.sectionChartReading`) of a section with pure tensor values `(x, y) ↦ u x ⊗ v y` are the
tensor products of the chart readings of `u` and `v`
(`Bundle.Trivialization.cutoffPushforwardSchwartz_cutoffFrameCoeff_externalTensor_apply`).

This file shows that, for these data, the `H¹` norm of the chart readings of a finite sum
`w = ∑ₐ uₐ ⊠ vₐ` of such sections is the norm of the intersection of the two partial Sobolev
spaces, up to the `L²` norm:

`‖w‖²_{H¹(M × N)} + ‖w‖²_{L²(M × N)} =`
`‖∑ₐ uₐ ⊗ vₐ‖²_{H¹(M) ⊗ L²(N)} + ‖∑ₐ uₐ ⊗ vₐ‖²_{L²(M) ⊗ H¹(N)}`

(`TauCeti.norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul`), and at order
`0` alone

`‖w‖_{L²(M × N)} = ‖∑ₐ uₐ ⊗ vₐ‖_{L²(M) ⊗ L²(N)}`

(`TauCeti.norm_sectionChartReading_zero_of_forall_apply_eq_tmul`). Here every
norm is a norm of chart readings: `H^s(M × N)` is read in the Hilbert sum `⨁ H^s(ℝⁿ⁺ᵐ)` indexed
by the product charts and the product basis, and `H^s(M) ⊗ H^r(N)` in Mathlib's tensor product of
the Hilbert sums `⨁ H^s(ℝⁿ)` and `⨁ H^r(ℝᵐ)`. In each product chart the reading of `w` is a finite
sum of tensor products of Schwartz functions on `ℝⁿ` and `ℝᵐ`, whose norms obey the Euclidean
identities `SchwartzMap.inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_sum`
and `SchwartzMap.inner_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_sum`;
summing over the product charts and product basis vectors factors the sum into the sums over the
charts and basis vectors of `M` and of `N`.

This is the identity behind the comparison of the Sobolev space `H¹` of a product, on which the
classical pseudodifferential operators of `M × N` act, with the intersection
`(H¹(M) ⊗̂ L²(N)) ∩ (L²(M) ⊗̂ H¹(N))`, the domain of an external product `D_P ⊗ 1 + Γ ⊗ D_Q` of
first order elliptic operators: for finite sums of products of smooth sections, such as the
partial sums of products of eigensections, the `H¹` norm plus the `L²` norm equals the norm of the
intersection. It is the chart counterpart of
`CovariantDerivative.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq`, which concerns the
Sobolev spaces defined by metric connections on real bundles, with the real Hilbert tensor product
and the Riemannian volume. Here the bundles are complex and `V ⊠ W` has the fibres `V x ⊗[ℂ] W y`;
for complex bundles regarded as real ones, the real external tensor product has the larger fibres
`V x ⊗[ℝ] W y`, so the connection statement does not describe this bundle.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the external product of elliptic operators on `V ⊠ W` over `M × N`).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections defined through charts, local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle Set TauCeti SchwartzMap
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap BesselPotentialSpace
  InnerProductSpace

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
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]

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

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
/-- In a product chart, the reading of a section with pure tensor values `u x ⊗ v y` is the tensor
product of the readings of `u` and `v`, in the form of the summands of
`SchwartzMap.inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_sum`. -/
private theorem cutoffPushforwardSchwartz_externalTensor_apply_eq_mul
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    (hσ : ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) (c : (ι × ι') × (κ × κ'))
    (z : CoordinateSpace (n + m)) :
    ((e c.1.1).prodEuclidean (e' c.1.2)).cutoffPushforwardSchwartz
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he c.1.1) (he' c.1.2))
        ((e c.1.1).prodEuclideanCutoff (e' c.1.2) (ψ c.1.1) (φ c.1.2))
        (((t c.1.1).externalTensor ℂ (t' c.1.2)).cutoffFrameCoeff
          ((ρ c.1.1).prodEuclideanMul (χ c.1.2))
          (Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ c.1.1) (hχ c.1.2))
          ((ProjectiveTensor.basis b b').coord c.2).toContinuousLinearMap σ) z =
      (e c.1.1).cutoffPushforwardSchwartz (he c.1.1) (ψ c.1.1)
          ((t c.1.1).cutoffFrameCoeff (ρ c.1.1) (hρ c.1.1) (b.coord c.2.1).toContinuousLinearMap u)
          (EuclideanSpace.finAddLinearIsometryEquivProd z).fst *
        (e' c.1.2).cutoffPushforwardSchwartz (he' c.1.2) (φ c.1.2)
          ((t' c.1.2).cutoffFrameCoeff (χ c.1.2) (hχ c.1.2)
            (b'.coord c.2.2).toContinuousLinearMap v)
          (EuclideanSpace.finAddLinearIsometryEquivProd z).snd := by
  rw [Trivialization.cutoffPushforwardSchwartz_cutoffFrameCoeff_externalTensor_apply b b'
    (he c.1.1) (he' c.1.2) (ψ c.1.1) (φ c.1.2) (hρ c.1.1) (hχ c.1.2) hσ, prodSMul_apply,
    smul_eq_mul, EuclideanSpace.fst_finAddLinearIsometryEquivProd,
    EuclideanSpace.snd_finAddLinearIsometryEquivProd]

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
/-- In a product chart, the reading of a finite sum of sections with pure tensor values
`uₐ x ⊗ vₐ y` is the sum of the tensor products of the readings of `uₐ` and `vₐ`, in the form of
the hypotheses of
`SchwartzMap.inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_sum`. -/
private theorem cutoffPushforwardSchwartz_sum_externalTensor_apply_eq_sum_mul {α : Type*}
    (s : Finset α) {u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    {v : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    {σ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    (hσ : ∀ a ∈ s, ∀ p, σ a p = (u a p.1 ⊗ₜ[ℂ] v a p.2 : ExternalTensor ℂ V W p))
    (c : (ι × ι') × (κ × κ')) (z : CoordinateSpace (n + m)) :
    ((e c.1.1).prodEuclidean (e' c.1.2)).cutoffPushforwardSchwartz
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he c.1.1) (he' c.1.2))
        ((e c.1.1).prodEuclideanCutoff (e' c.1.2) (ψ c.1.1) (φ c.1.2))
        (((t c.1.1).externalTensor ℂ (t' c.1.2)).cutoffFrameCoeff
          ((ρ c.1.1).prodEuclideanMul (χ c.1.2))
          (Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ c.1.1) (hχ c.1.2))
          ((ProjectiveTensor.basis b b').coord c.2).toContinuousLinearMap (∑ a ∈ s, σ a)) z =
      ∑ a ∈ s, (e c.1.1).cutoffPushforwardSchwartz (he c.1.1) (ψ c.1.1)
          ((t c.1.1).cutoffFrameCoeff (ρ c.1.1) (hρ c.1.1) (b.coord c.2.1).toContinuousLinearMap
            (u a))
          (EuclideanSpace.finAddLinearIsometryEquivProd z).fst *
        (e' c.1.2).cutoffPushforwardSchwartz (he' c.1.2) (φ c.1.2)
          ((t' c.1.2).cutoffFrameCoeff (χ c.1.2) (hχ c.1.2)
            (b'.coord c.2.2).toContinuousLinearMap (v a))
          (EuclideanSpace.finAddLinearIsometryEquivProd z).snd := by
  simp only [map_sum, sum_apply]
  exact Finset.sum_congr rfl fun a ha ↦
    cutoffPushforwardSchwartz_externalTensor_apply_eq_mul he ψ t ρ hρ b he' φ t' χ hχ b'
      (hσ a ha) c z

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + m))] in
/-- The squared norm of a finite sum of pure tensors in the tensor product of the Hilbert sums of
the chart readings of order `r` of sections of `V` and of order `r'` of sections of `W`, written
as one sum over the product charts and product basis vectors. -/
private theorem norm_sum_sectionChartReading_tmul_sq_eq_sum {α : Type*} (s : Finset α)
    (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    (r r' : ℝ) :
    (‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b r (u a) ⊗ₜ[ℂ]
        sectionChartReading he' φ t' χ hχ b' r' (v a)‖ : ℂ) ^ 2 =
      ∑ c : (ι × ι') × (κ × κ'), ∑ a ∈ s, ∑ a' ∈ s,
        ⟪sectionChartReading he ψ t ρ hρ b r (u a) (c.1.1, c.2.1),
            sectionChartReading he ψ t ρ hρ b r (u a') (c.1.1, c.2.1)⟫_ℂ *
          ⟪sectionChartReading he' φ t' χ hχ b' r' (v a) (c.1.2, c.2.2),
            sectionChartReading he' φ t' χ hχ b' r' (v a') (c.1.2, c.2.2)⟫_ℂ := by
  refine (TensorProduct.norm_sum_tmul_sq s _ _).trans ?_
  -- Factor each product of a sum over `ι × κ` and a sum over `ι' × κ'` as one sum over the
  -- product charts and product basis vectors.
  have hprod (f : ι × κ → ℂ) (g : ι' × κ' → ℂ) :
      (∑ p, f p) * ∑ q, g q = ∑ c : (ι × ι') × (κ × κ'), f (c.1.1, c.2.1) * g (c.1.2, c.2.2) := by
    simpa only [Finset.univ_product_univ] using
      (Finset.sum_product_product_mul_eq_sum_mul_sum
        (Finset.univ : Finset ι) (Finset.univ : Finset ι')
        (Finset.univ : Finset κ) (Finset.univ : Finset κ') f g).symm
  simp only [PiLp.inner_apply, hprod]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- **The `H¹` norm of a finite sum of external tensor products.** Read sections of `V ⊠ W` over
`M × N` with the product data of chart data `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` of `V` and
`(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` of `W`. If `σₐ (x, y) = uₐ x ⊗ vₐ y` for every `a ∈ s`, then the chart
readings of `w = ∑ₐ σₐ` satisfy

`‖w‖²_{H¹} + ‖w‖²_{L²} = ‖∑ₐ uₐ ⊗ vₐ‖²_{H¹ ⊗ L²} + ‖∑ₐ uₐ ⊗ vₐ‖²_{L² ⊗ H¹}`,

where on the right `H^s ⊗ H^r` is Mathlib's tensor product of the Hilbert sums of the chart
readings of order `s` of sections of `V` and of order `r` of sections of `W`. -/
theorem norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul {α : Type*}
    (s : Finset α) (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    (σ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
    (hσ : ∀ a ∈ s, ∀ p, σ a p = (u a p.1 ⊗ₜ[ℂ] v a p.2 : ExternalTensor ℂ V W p)) :
    ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1 (∑ a ∈ s, σ a)‖ ^ 2 +
    ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 0 (∑ a ∈ s, σ a)‖ ^ 2 =
      ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (u a) ⊗ₜ[ℂ]
          sectionChartReading he' φ t' χ hχ b' 0 (v a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 0 (u a) ⊗ₜ[ℂ]
          sectionChartReading he' φ t' χ hχ b' 1 (v a)‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  refine (congrArg₂ (· + ·) (PiLp.norm_sq_eq_sum_inner (𝕜 := ℂ) _)
    (PiLp.norm_sq_eq_sum_inner (𝕜 := ℂ) _)).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (norm_sum_sectionChartReading_tmul_sq_eq_sum he ψ t ρ hρ b he' φ t' χ hχ b' s u v 1 0).symm
      (norm_sum_sectionChartReading_tmul_sq_eq_sum he ψ t ρ hρ b he' φ t' χ hχ b' s u v 0 1).symm))
  simp only [← Finset.sum_add_distrib]
  -- In each product chart, the Euclidean identity for finite sums of tensor products.
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := cutoffPushforwardSchwartz_sum_externalTensor_apply_eq_sum_mul he ψ t ρ hρ b he' φ t'
    χ hχ b' s hσ c
  simp only [sectionChartReading_apply]
  exact inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_sum
    EuclideanSpace.finAddLinearIsometryEquivProd s s hc hc

/-- **The `L²` norm of a finite sum of external tensor products.** Read sections of `V ⊠ W` over
`M × N` with the product data of chart data `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` of `V` and
`(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` of `W`. If `σₐ (x, y) = uₐ x ⊗ vₐ y` for every `a ∈ s`, then the chart
readings of order `0` of `w = ∑ₐ σₐ` satisfy

`‖w‖_{L²} = ‖∑ₐ uₐ ⊗ vₐ‖_{L² ⊗ L²}`,

where on the right `L² ⊗ L²` is Mathlib's tensor product of the Hilbert sums of the chart readings
of order `0` of sections of `V` and of sections of `W`. -/
theorem norm_sectionChartReading_zero_of_forall_apply_eq_tmul {α : Type*}
    (s : Finset α) (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    (σ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
    (hσ : ∀ a ∈ s, ∀ p, σ a p = (u a p.1 ⊗ₜ[ℂ] v a p.2 : ExternalTensor ℂ V W p)) :
    ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 0 (∑ a ∈ s, σ a)‖ =
      ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 0 (u a) ⊗ₜ[ℂ]
          sectionChartReading he' φ t' χ hχ b' 0 (v a)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective ?_)
  push_cast
  refine (PiLp.norm_sq_eq_sum_inner (𝕜 := ℂ) _).trans (Eq.trans ?_
    (norm_sum_sectionChartReading_tmul_sq_eq_sum he ψ t ρ hρ b he' φ t' χ hχ b' s u v 0 0).symm)
  -- In each product chart, the Euclidean identity for finite sums of tensor products.
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := cutoffPushforwardSchwartz_sum_externalTensor_apply_eq_sum_mul he ψ t ρ hρ b he' φ t'
    χ hχ b' s hσ c
  simp only [sectionChartReading_apply]
  exact inner_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_sum
    EuclideanSpace.finAddLinearIsometryEquivProd s s hc hc

end TauCeti
