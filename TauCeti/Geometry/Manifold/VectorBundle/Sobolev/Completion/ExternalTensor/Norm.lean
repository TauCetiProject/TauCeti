/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.InnerProductSpace.Euclidean.Prod.Basic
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

By the identity at order `0`, operators `A` and `B` of the factors that are bounded in the
readings of order `0` send `σ = ∑ₐ uₐ ⊠ vₐ` to a sum `∑ₐ A uₐ ⊠ B vₐ` whose `L²` norm is at most
the product of their bounds times that of `σ`
(`TauCeti.norm_sectionChartReading_zero_le_of_forall_apply_eq_sum_tmul`). By the identity at
order `1`, the `H¹` norm of `σ` bounds its norms in `H¹ ⊗ L²` and `L² ⊗ H¹`
(`TauCeti.norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_left`,
`TauCeti.norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_right`), so when one of the factor
operators is instead bounded from the readings of order `1` to those of order `0`, the `L²` norms
of such sums are bounded in terms of the `H¹` norm of `σ`
(`TauCeti.norm_sectionChartReading_zero_le_of_forall_apply_eq_add_rTensor`,
`TauCeti.norm_sectionChartReading_zero_le_of_forall_apply_eq_add_lTensor`). For the amplifications
`S ⊗ 1` and `1 ⊗ S` of an operator `S` of a factor, compared with `S P ⊗ K` and `P ⊗ S K` for
operators `P` and `K` close to the identity, this gives the bounds
`TauCeti.norm_sectionChartReading_zero_sum_sub_sum_rTensor_le` and
`TauCeti.norm_sectionChartReading_zero_sum_sub_sum_lTensor_le`.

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


/-! ### Bounds for finite sums of external tensor products -/

section Bounds

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)]
  [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [VectorBundle ℂ F' V']
  [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, CoordinateSpace n)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F' G) (ExternalTensor ℂ V' W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F' G) (ExternalTensor ℂ V' W)
    𝓘(ℝ, CoordinateSpace (n + m))]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  {W' : N → Type*} [TopologicalSpace (TotalSpace G' W')] [∀ y, AddCommGroup (W' y)]
  [∀ y, Module ℝ (W' y)] [∀ y, Module ℂ (W' y)] [∀ y, TopologicalSpace (W' y)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [VectorBundle ℂ G' W']
  [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, CoordinateSpace m)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G') (ExternalTensor ℂ V W')]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G') (ExternalTensor ℂ V W')
    𝓘(ℝ, CoordinateSpace (n + m))]
  [VectorBundle ℝ (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W')]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W')
    𝓘(ℝ, CoordinateSpace (n + m))]
  {ι₂ κ₂ ι₂' κ₂' : Type*} [Fintype ι₂] [Fintype κ₂] [Fintype ι₂'] [Fintype κ₂']
  {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)) (t₂ : ι₂ → Trivialization F' (π F' V'))
  [∀ i, MemTrivializationAtlas (t₂ i)] (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet) (b₂ : Module.Basis κ₂ ℂ F')
  {e₂' : ι₂' → OpenPartialHomeomorph N (CoordinateSpace m)}
  (he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)
  (φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ))
  (t₂' : ι₂' → Trivialization G' (π G' W')) [∀ j, MemTrivializationAtlas (t₂' j)]
  (χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯)
  (hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet) (b₂' : Module.Basis κ₂' ℂ G')

/-- The arithmetic of `TauCeti.norm_sectionChartReading_zero_le_of_forall_apply_eq_add_rTensor` and
`TauCeti.norm_sectionChartReading_zero_le_of_forall_apply_eq_add_lTensor`: from `a ≤ ε₁ x₀`,
`c ≤ K d`, `d ≤ ε₂ y`, `x₀ ≤ x₁` and `y ≤ 2 x₁` follows `a + c ≤ (ε₁ + 2 K ε₂) x₁`. -/
private theorem add_le_add_two_mul_mul_of_le {ε₁ K ε₂ a c d x₀ x₁ y : ℝ} (hε₁ : 0 ≤ ε₁)
    (hK : 0 ≤ K) (hε₂ : 0 ≤ ε₂) (ha : a ≤ ε₁ * x₀) (hc : c ≤ K * d) (hd : d ≤ ε₂ * y)
    (hx : x₀ ≤ x₁) (hy : y ≤ 2 * x₁) : a + c ≤ (ε₁ + 2 * K * ε₂) * x₁ := by
  linarith [mul_le_mul_of_nonneg_left hx hε₁, mul_le_mul_of_nonneg_left hd hK,
    mul_le_mul_of_nonneg_left hy (mul_nonneg hK hε₂)]

/-- If `S` is bounded by `K_S` and `S (1 - P)` by `ε`, measured by `‖f ·‖` against `g`, then `S P`
is bounded by `|K_S| + ε`. -/
private theorem norm_apply_comp_le_abs_add_mul {X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [SeminormedAddCommGroup Z] [Module ℂ Z] (f : Y →ₗ[ℂ] Z)
    {S : X →ₗ[ℂ] Y} {P : X →ₗ[ℂ] X} {g : X → ℝ} (hg : ∀ u, 0 ≤ g u) {KS ε : ℝ}
    (hS : ∀ u, ‖f (S u)‖ ≤ KS * g u) (hP : ∀ u, ‖f (S (u - P u))‖ ≤ ε * g u) (u : X) :
    ‖f ((S ∘ₗ P) u)‖ ≤ (|KS| + ε) * g u := by
  have h : (S ∘ₗ P) u = S u - S (u - P u) := by simp
  rw [h, map_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((hS u).trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) (hg u))) (hP u))

omit [VectorBundle ℝ (ProjectiveTensor ℂ F' G) (ExternalTensor ℂ V' W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F' G) (ExternalTensor ℂ V' W)
    𝓘(ℝ, CoordinateSpace (n + m))]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G') (ExternalTensor ℂ V W')]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G') (ExternalTensor ℂ V W')
    𝓘(ℝ, CoordinateSpace (n + m))] in
/-- **Tensor products of operators bounded on `L²`.** In product chart data, the chart norm of
order `0` of a finite sum `σ = ∑ₗ uₗ ⊠ vₗ` is the norm of `∑ₗ uₗ ⊗ vₗ` in the tensor product of the
readings of order `0` of the factors, so maps `A` and `B` of the factors bounded by `KA` and `KB`
in these readings send it to the sum `σ' = ∑ₗ A uₗ ⊠ B vₗ`, of norm at most `KA KB ‖σ‖`. -/
theorem norm_sectionChartReading_zero_le_of_forall_apply_eq_sum_tmul
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯}
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G', W'⟯}
    {KA KB : ℝ} (hKA₀ : 0 ≤ KA) (hKA : ∀ w, ‖sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 0 (A w)‖ ≤
      KA * ‖sectionChartReading he ψ t ρ hρ b 0 w‖)
    (hKB : ∀ w, ‖sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 0 (B w)‖ ≤
      KB * ‖sectionChartReading he' φ t' χ hχ b' 0 w‖)
    {k : ℕ} (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F' G', ExternalTensor ℂ V' W'⟯}
    (hσ : ∀ p, σ p = ∑ i, (u i p.1 ⊗ₜ[ℂ] v i p.2 : ExternalTensor ℂ V W p))
    (hσ' : ∀ p, σ' p = ∑ i, (A (u i) p.1 ⊗ₜ[ℂ] B (v i) p.2 : ExternalTensor ℂ V' W' p)) :
    ‖sectionChartReading (fun ij : ι₂ × ι₂' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he₂ ij.1) (he₂' ij.2))
      (fun ij ↦ (e₂ ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ₂ ij.1) (φ₂ ij.2))
      (fun ij ↦ (t₂ ij.1).externalTensor ℂ (t₂' ij.2))
      (fun ij ↦ (ρ₂ ij.1).prodEuclideanMul (χ₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ₂ ij.1) (hχ₂ ij.2)) (ProjectiveTensor.basis b₂ b₂') 0 σ'‖ ≤
      KA * (KB * ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') 0 σ‖) := by
  -- `σ` and `σ'` are the sums of the sections `uₖ ⊠ vₖ` and `A uₖ ⊠ B vₖ`.
  have hσs : σ = ∑ i, ((u i).externalTensorComplex (v i)).prodEuclideanChartedSpace := by
    ext p
    rw [hσ, ContMDiffSection.coe_sum, Finset.sum_apply]
    simp
  have hσs' : σ' = ∑ i, ((A (u i)).externalTensorComplex (B (v i))).prodEuclideanChartedSpace := by
    ext p
    rw [hσ', ContMDiffSection.coe_sum, Finset.sum_apply]
    simp
  rw [hσs', hσs, norm_sectionChartReading_zero_of_forall_apply_eq_tmul he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂
      t₂' χ₂ hχ₂ b₂' Finset.univ (fun i ↦ A (u i)) (fun i ↦ B (v i)) _ fun _ _ _ ↦ by simp,
    norm_sectionChartReading_zero_of_forall_apply_eq_tmul he ψ t ρ hρ b he' φ t' χ hχ b'
      Finset.univ u v _ fun _ _ _ ↦ by simp]
  -- Apply the bound of `A` in the first factor, then that of `B` in the second.
  refine (TensorProduct.norm_sum_tmul_le_of_norm_le_left _
    (sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 0 ∘ₗ A) hKA Finset.univ u _).trans ?_
  gcongr
  exact TensorProduct.norm_sum_tmul_le_of_norm_le_right _
    (sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 0 ∘ₗ B) hKB Finset.univ _ v

/-- The `H¹` norm of `σ = ∑ₗ uₗ ⊠ vₗ` bounds the norms of `∑ₗ uₗ ⊗ vₗ` in `H¹ ⊗ L²` and in
`L² ⊗ H¹`, up to a factor `2`; the two halves are
`norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_left` and `_right`. -/
private theorem norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_left_and_right {α : Type*}
    (s : Finset α) (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    (hσ : ∀ p, σ p = ∑ l ∈ s, (u l p.1 ⊗ₜ[ℂ] v l p.2 : ExternalTensor ℂ V W p)) :
    ‖∑ l ∈ s, sectionChartReading he ψ t ρ hρ b 1 (u l) ⊗ₜ[ℂ]
        sectionChartReading he' φ t' χ hχ b' 0 (v l)‖ ≤ 2 * ‖sectionChartReading
      (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') 1 σ‖ ∧
    ‖∑ l ∈ s, sectionChartReading he ψ t ρ hρ b 0 (u l) ⊗ₜ[ℂ]
        sectionChartReading he' φ t' χ hχ b' 1 (v l)‖ ≤ 2 * ‖sectionChartReading
      (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') 1 σ‖ := by
  have key : ∀ x y z w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → z ≤ w → w ^ 2 + z ^ 2 = x ^ 2 + y ^ 2 →
      x ≤ 2 * w ∧ y ≤ 2 * w := fun x y z w hx hy hz hzw h ↦ by
    have hzw2 : z ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hz hzw 2
    constructor <;> refine (pow_le_pow_iff_left₀ (by assumption) (by linarith) two_ne_zero).1 ?_ <;>
      nlinarith
  have hσs : σ = ∑ l ∈ s, ((u l).externalTensorComplex (v l)).prodEuclideanChartedSpace := by
    ext p
    simp [hσ]
  have hid := norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul he ψ t ρ
    hρ b he' φ t' χ hχ b' s u v
    (fun l ↦ ((u l).externalTensorComplex (v l)).prodEuclideanChartedSpace) fun _ _ _ ↦ by simp
  rw [← hσs] at hid
  exact key _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_sectionChartReading_le_of_le _ _ _ _ _ _ zero_le_one σ) hid

/-- **The partial Sobolev norm of `H¹ ⊗ L²` of a finite sum.** In product chart data, the `H¹`
norm of `σ = ∑ₗ uₗ ⊠ vₗ` bounds, up to a factor `2`, the norm of `∑ₗ uₗ ⊗ vₗ` in the tensor
product of the readings of order `1` of the first factor and of order `0` of the second. -/
theorem norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_left {α : Type*}
    (s : Finset α) (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    (hσ : ∀ p, σ p = ∑ l ∈ s, (u l p.1 ⊗ₜ[ℂ] v l p.2 : ExternalTensor ℂ V W p)) :
    ‖∑ l ∈ s, sectionChartReading he ψ t ρ hρ b 1 (u l) ⊗ₜ[ℂ]
        sectionChartReading he' φ t' χ hχ b' 0 (v l)‖ ≤ 2 * ‖sectionChartReading
      (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') 1 σ‖ :=
  (norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_left_and_right he ψ t ρ hρ b he' φ t' χ
    hχ b' s u v hσ).1

/-- **The partial Sobolev norm of `L² ⊗ H¹` of a finite sum.** In product chart data, the `H¹`
norm of `σ = ∑ₗ uₗ ⊠ vₗ` bounds, up to a factor `2`, the norm of `∑ₗ uₗ ⊗ vₗ` in the tensor
product of the readings of order `0` of the first factor and of order `1` of the second. -/
theorem norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_right {α : Type*}
    (s : Finset α) (u : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    (hσ : ∀ p, σ p = ∑ l ∈ s, (u l p.1 ⊗ₜ[ℂ] v l p.2 : ExternalTensor ℂ V W p)) :
    ‖∑ l ∈ s, sectionChartReading he ψ t ρ hρ b 0 (u l) ⊗ₜ[ℂ]
        sectionChartReading he' φ t' χ hχ b' 1 (v l)‖ ≤ 2 * ‖sectionChartReading
      (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') 1 σ‖ :=
  (norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_left_and_right he ψ t ρ hρ b he' φ t' χ
    hχ b' s u v hσ).2

/-- **Bounds for sums of tensor products of operators, gaining a derivative in the second
factor.** In product chart data, let `σ = ∑ₗ sₗ ⊠ uₗ` and
`τ = ∑ₗ A₁ sₗ ⊠ uₗ + ∑ₗ A₂ sₗ ⊠ B uₗ`, where `A₁` and `A₂` are bounded by `ε₁` and `K` in the
readings of order `0` and `B` gains a derivative with bound `ε₂`:
`‖B v‖_{H⁰} ≤ ε₂ ‖v‖_{H¹}`. Then `‖τ‖_{H⁰} ≤ (ε₁ + 2 K ε₂) ‖σ‖_{H¹}`. The second sum is controlled
through the partial Sobolev norm of `L² ⊗ H¹`, which the `H¹` norm of `M × N` dominates. -/
theorem norm_sectionChartReading_zero_le_of_forall_apply_eq_add_rTensor
    {A₁ A₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯}
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    {ε₁ K ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hK : 0 ≤ K) (hε₂ : 0 ≤ ε₂)
    (hA₁ : ∀ u, ‖sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 0 (A₁ u)‖ ≤
      ε₁ * ‖sectionChartReading he ψ t ρ hρ b 0 u‖)
    (hA₂ : ∀ u, ‖sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 0 (A₂ u)‖ ≤
      K * ‖sectionChartReading he ψ t ρ hρ b 0 u‖)
    (hB : ∀ v, ‖sectionChartReading he' φ t' χ hχ b' 0 (B v)‖ ≤
      ε₂ * ‖sectionChartReading he' φ t' χ hχ b' 1 v‖)
    {k : ℕ} (s : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    {τ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F' G, ExternalTensor ℂ V' W⟯}
    (hσ : ∀ p, σ p = ∑ l, (s l p.1 ⊗ₜ[ℂ] u l p.2 : ExternalTensor ℂ V W p))
    (hτ : ∀ p, τ p = ∑ l, (A₁ (s l) p.1 ⊗ₜ[ℂ] u l p.2 : ExternalTensor ℂ V' W p) +
      ∑ l, (A₂ (s l) p.1 ⊗ₜ[ℂ] B (u l) p.2 : ExternalTensor ℂ V' W p)) :
    ‖sectionChartReading (fun ij : ι₂ × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he₂ ij.1) (he' ij.2))
      (fun ij ↦ (e₂ ij.1).prodEuclideanCutoff (e' ij.2) (ψ₂ ij.1) (φ ij.2))
      (fun ij ↦ (t₂ ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ₂ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ₂ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b₂ b') 0 τ‖ ≤
      (ε₁ + 2 * K * ε₂) * ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') 1 σ‖ := by
  -- The two sums making up `τ`, as sums of sections with pure tensor values.
  have hτs : τ = ∑ l, ((A₁ (s l)).externalTensorComplex (u l)).prodEuclideanChartedSpace +
      ∑ l, ((A₂ (s l)).externalTensorComplex (B (u l))).prodEuclideanChartedSpace := by
    ext p
    simp [hτ]
  have h0 := norm_sectionChartReading_le_of_le (fun ij : ι × ι' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
    (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
    (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
    (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
    (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') zero_le_one σ
  have h01 := norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_right he ψ t ρ hρ b he' φ t'
    χ hχ b' Finset.univ s u hσ
  rw [hτs, map_add]
  refine (norm_add_le _ _).trans ?_
  -- The first sum is bounded on `L²`, the second through the gain of `B`.
  have h₁ := norm_sectionChartReading_zero_le_of_forall_apply_eq_sum_tmul he ψ t ρ hρ b he' φ t' χ
    hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he' φ t' χ hχ b' hε₁ hA₁ (B := LinearMap.id) (KB := 1)
    (fun w ↦ by simp) s u hσ
    (σ' := ∑ l, ((A₁ (s l)).externalTensorComplex (u l)).prodEuclideanChartedSpace)
    fun p ↦ by simp
  rw [one_mul] at h₁
  rw [norm_sectionChartReading_zero_of_forall_apply_eq_tmul he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he' φ t' χ hχ b'
    Finset.univ (fun l ↦ A₂ (s l)) (fun l ↦ B (u l))
    (fun l ↦ ((A₂ (s l)).externalTensorComplex (B (u l))).prodEuclideanChartedSpace)
    fun _ _ _ ↦ by simp]
  have h₂ := TensorProduct.norm_sum_tmul_le_of_norm_le_left
    (sectionChartReading he ψ t ρ hρ b 0) (sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 0 ∘ₗ A₂) hA₂
    Finset.univ s fun l ↦ sectionChartReading he' φ t' χ hχ b' 0 (B (u l))
  have h₃ := TensorProduct.norm_sum_tmul_le_of_norm_le_right
    (sectionChartReading he' φ t' χ hχ b' 1) (sectionChartReading he' φ t' χ hχ b' 0 ∘ₗ B) hB
    Finset.univ (fun l ↦ sectionChartReading he ψ t ρ hρ b 0 (s l)) u
  simp only [LinearMap.coe_comp, Function.comp_apply] at h₂ h₃
  exact add_le_add_two_mul_mul_of_le hε₁ hK hε₂ h₁ h₂ h₃ h0 h01

/-- **Bounds for sums of tensor products of operators, gaining a derivative in the first
factor.** In product chart data, let `σ = ∑ₗ sₗ ⊠ uₗ` and
`τ = ∑ₗ sₗ ⊠ B₁ uₗ + ∑ₗ A sₗ ⊠ B₂ uₗ`, where `B₁` and `B₂` are bounded by `ε₁` and `K` in the
readings of order `0` and `A` gains a derivative with bound `ε₂`:
`‖A u‖_{H⁰} ≤ ε₂ ‖u‖_{H¹}`. Then `‖τ‖_{H⁰} ≤ (ε₁ + 2 K ε₂) ‖σ‖_{H¹}`. The second sum is controlled
through the partial Sobolev norm of `H¹ ⊗ L²`, which the `H¹` norm of `M × N` dominates. -/
theorem norm_sectionChartReading_zero_le_of_forall_apply_eq_add_lTensor
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    {B₁ B₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G', W'⟯}
    {ε₁ K ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hK : 0 ≤ K) (hε₂ : 0 ≤ ε₂)
    (hB₁ : ∀ v, ‖sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 0 (B₁ v)‖ ≤
      ε₁ * ‖sectionChartReading he' φ t' χ hχ b' 0 v‖)
    (hB₂ : ∀ v, ‖sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 0 (B₂ v)‖ ≤
      K * ‖sectionChartReading he' φ t' χ hχ b' 0 v‖)
    (hA : ∀ u, ‖sectionChartReading he ψ t ρ hρ b 0 (A u)‖ ≤
      ε₂ * ‖sectionChartReading he ψ t ρ hρ b 1 u‖)
    {k : ℕ} (s : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    {τ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G', ExternalTensor ℂ V W'⟯}
    (hσ : ∀ p, σ p = ∑ l, (s l p.1 ⊗ₜ[ℂ] u l p.2 : ExternalTensor ℂ V W p))
    (hτ : ∀ p, τ p = ∑ l, (s l p.1 ⊗ₜ[ℂ] B₁ (u l) p.2 : ExternalTensor ℂ V W' p) +
      ∑ l, (A (s l) p.1 ⊗ₜ[ℂ] B₂ (u l) p.2 : ExternalTensor ℂ V W' p)) :
    ‖sectionChartReading (fun ij : ι × ι₂' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he₂' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ ij.1) (φ₂ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t₂' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ₂ ij.2)) (ProjectiveTensor.basis b b₂') 0 τ‖ ≤
      (ε₁ + 2 * K * ε₂) * ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') 1 σ‖ := by
  -- The two sums making up `τ`, as sums of sections with pure tensor values.
  have hτs : τ = ∑ l, ((s l).externalTensorComplex (B₁ (u l))).prodEuclideanChartedSpace +
      ∑ l, ((A (s l)).externalTensorComplex (B₂ (u l))).prodEuclideanChartedSpace := by
    ext p
    simp [hτ]
  have h0 := norm_sectionChartReading_le_of_le (fun ij : ι × ι' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
    (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
    (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
    (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
    (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') zero_le_one σ
  have h10 := norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_left he ψ t ρ hρ b he' φ t'
    χ hχ b' Finset.univ s u hσ
  rw [hτs, map_add]
  refine (norm_add_le _ _).trans ?_
  -- The first sum is bounded on `L²`, the second through the gain of `A`.
  have h₁ := norm_sectionChartReading_zero_le_of_forall_apply_eq_sum_tmul he ψ t ρ hρ b he' φ t' χ
    hχ b' he ψ t ρ hρ b he₂' φ₂ t₂' χ₂ hχ₂ b₂' zero_le_one (A := LinearMap.id) (fun w ↦ by simp)
    hB₁ s u hσ
    (σ' := ∑ l, ((s l).externalTensorComplex (B₁ (u l))).prodEuclideanChartedSpace)
    fun p ↦ by simp
  rw [one_mul] at h₁
  rw [norm_sectionChartReading_zero_of_forall_apply_eq_tmul he ψ t ρ hρ b he₂' φ₂ t₂' χ₂ hχ₂ b₂'
    Finset.univ (fun l ↦ A (s l)) (fun l ↦ B₂ (u l))
    (fun l ↦ ((A (s l)).externalTensorComplex (B₂ (u l))).prodEuclideanChartedSpace)
    fun _ _ _ ↦ by simp]
  have h₂ := TensorProduct.norm_sum_tmul_le_of_norm_le_right
    (sectionChartReading he' φ t' χ hχ b' 0) (sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 0 ∘ₗ B₂)
    hB₂ Finset.univ (fun l ↦ sectionChartReading he ψ t ρ hρ b 0 (A (s l))) u
  have h₃ := TensorProduct.norm_sum_tmul_le_of_norm_le_left
    (sectionChartReading he ψ t ρ hρ b 1) (sectionChartReading he ψ t ρ hρ b 0 ∘ₗ A) hA
    Finset.univ s fun l ↦ sectionChartReading he' φ t' χ hχ b' 0 (u l)
  simp only [LinearMap.coe_comp, Function.comp_apply] at h₂ h₃
  exact add_le_add_two_mul_mul_of_le hε₁ hK hε₂ h₁ h₂ h₃ h0 h10

/-- **Approximating `S ⊗ 1` on finite sums.** In product chart data, for finite sums
`σ = ∑ₗ sₗ ⊠ uₗ`, the difference
`∑ₗ S sₗ ⊠ uₗ - ∑ₗ S (P sₗ) ⊠ K uₗ = ∑ₗ S (sₗ - P sₗ) ⊠ uₗ + ∑ₗ S (P sₗ) ⊠ (uₗ - K uₗ)` has
`L²` norm at most `(ε₁ + 2 (|K_S| + ε₁) ε₂) ‖σ‖_{H¹}` when, in the readings of the factors, `S`
is bounded by `K_S` and `S (1 - P)` by `ε₁` on `L²`, and `1 - K` by `ε₂` from `H¹` to `L²`. -/
theorem norm_sectionChartReading_zero_sum_sub_sum_rTensor_le
    {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    {KS ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hS : ∀ u, ‖sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 0 (S u)‖ ≤
      KS * ‖sectionChartReading he ψ t ρ hρ b 0 u‖)
    (hP : ∀ u, ‖sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 0 (S (u - P u))‖ ≤
      ε₁ * ‖sectionChartReading he ψ t ρ hρ b 0 u‖)
    (hK : ∀ v, ‖sectionChartReading he' φ t' χ hχ b' 0 (v - K v)‖ ≤
      ε₂ * ‖sectionChartReading he' φ t' χ hχ b' 1 v‖)
    {k : ℕ} (s : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
    ‖sectionChartReading (fun ij : ι₂ × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he₂ ij.1) (he' ij.2))
      (fun ij ↦ (e₂ ij.1).prodEuclideanCutoff (e' ij.2) (ψ₂ ij.1) (φ ij.2))
      (fun ij ↦ (t₂ ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ₂ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ₂ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b₂ b') 0
      (∑ l, ((S (s l)).externalTensorComplex (u l)).prodEuclideanChartedSpace -
        ∑ l, ((S (P (s l))).externalTensorComplex (K (u l))).prodEuclideanChartedSpace)‖ ≤
      (ε₁ + 2 * (|KS| + ε₁) * ε₂) * ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') 1
      (∑ l, ((s l).externalTensorComplex (u l)).prodEuclideanChartedSpace)‖ := by
  refine norm_sectionChartReading_zero_le_of_forall_apply_eq_add_rTensor he ψ t ρ hρ b he' φ t' χ
    hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hε₁ (by positivity) hε₂ (A₁ := S ∘ₗ (LinearMap.id - P))
    (by simpa using hP) (norm_apply_comp_le_abs_add_mul _ (fun _ ↦ norm_nonneg _) hS hP)
    (B := LinearMap.id - K) (by simpa using hK) s u
    (fun p ↦ by simp) fun p ↦ ?_
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    ExternalTensor.sub_tmul, ExternalTensor.tmul_sub, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  abel

/-- **Approximating `1 ⊗ S` on finite sums.** In product chart data, for finite sums
`σ = ∑ₗ sₗ ⊠ uₗ`, the difference
`∑ₗ sₗ ⊠ S uₗ - ∑ₗ P sₗ ⊠ S (K uₗ) = ∑ₗ sₗ ⊠ S (uₗ - K uₗ) + ∑ₗ (sₗ - P sₗ) ⊠ S (K uₗ)` has
`L²` norm at most `(ε₁ + 2 (|K_S| + ε₁) ε₂) ‖σ‖_{H¹}` when, in the readings of the factors, `S`
is bounded by `K_S` and `S (1 - K)` by `ε₁` on `L²`, and `1 - P` by `ε₂` from `H¹` to `L²`. -/
theorem norm_sectionChartReading_zero_sum_sub_sum_lTensor_le
    {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G', W'⟯}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    {KS ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hS : ∀ v, ‖sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 0 (S v)‖ ≤
      KS * ‖sectionChartReading he' φ t' χ hχ b' 0 v‖)
    (hK : ∀ v, ‖sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 0 (S (v - K v))‖ ≤
      ε₁ * ‖sectionChartReading he' φ t' χ hχ b' 0 v‖)
    (hP : ∀ u, ‖sectionChartReading he ψ t ρ hρ b 0 (u - P u)‖ ≤
      ε₂ * ‖sectionChartReading he ψ t ρ hρ b 1 u‖)
    {k : ℕ} (s : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
    ‖sectionChartReading (fun ij : ι × ι₂' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he₂' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ ij.1) (φ₂ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t₂' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ₂ ij.2)) (ProjectiveTensor.basis b b₂') 0
      (∑ l, ((s l).externalTensorComplex (S (u l))).prodEuclideanChartedSpace -
        ∑ l, ((P (s l)).externalTensorComplex (S (K (u l)))).prodEuclideanChartedSpace)‖ ≤
      (ε₁ + 2 * (|KS| + ε₁) * ε₂) * ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') 1
      (∑ l, ((s l).externalTensorComplex (u l)).prodEuclideanChartedSpace)‖ := by
  refine norm_sectionChartReading_zero_le_of_forall_apply_eq_add_lTensor he ψ t ρ hρ b he' φ t' χ
    hχ b' he₂' φ₂ t₂' χ₂ hχ₂ b₂' hε₁ (by positivity) hε₂ (B₁ := S ∘ₗ (LinearMap.id - K))
    (by simpa using hK) (norm_apply_comp_le_abs_add_mul _ (fun _ ↦ norm_nonneg _) hS hK)
    (A := LinearMap.id - P) (by simpa using hP) s u
    (fun p ↦ by simp) fun p ↦ ?_
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    ExternalTensor.sub_tmul, ExternalTensor.tmul_sub, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  abel

end Bounds

end TauCeti
