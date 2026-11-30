/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.Variational.TensorProduct
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Eigenbasis
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The Sobolev space `H¹` of a closed product as an intersection of tensor products

Let `M` and `N` be closed manifolds with smooth Riemannian metrics, and give `M × N` the product
metric. The space `L²(M × N)` is the completed Hilbert tensor product `L²(M) ⊗̂ L²(N)`, through the
unitary `U` sending `f ⊗ g` to `(x, y) ↦ f x * g y` (`TauCeti.Manifold.prodL2Equiv`: the unitary
`MeasureTheory.Lp.completedTensorProdEquiv`, read in `L²(M × N)` through the equality of the
Riemannian volume of `M × N` with the product of the volumes). Inside it lie the two completed
tensor products

`H¹(M) ⊗̂ L²(N)` and `L²(M) ⊗̂ H¹(N)`,

the images of the amplifications `ι_M ⊗ 1` and `1 ⊗ ι_N` of the inclusions `ι : H¹ → L²`
(`ContinuousLinearMap.rTensorCompletion`, `ContinuousLinearMap.lTensorCompletion`): the functions
with one derivative in the `M`-direction, respectively in the `N`-direction. This file proves that
`H¹(M × N)` is their intersection,

`U f ∈ H¹(M × N) ↔ f ∈ H¹(M) ⊗̂ L²(N) ∧ f ∈ L²(M) ⊗̂ H¹(N)`

(`TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`), with the norm identity

`‖w‖²_{H¹(M × N)} + ‖w‖²_{L²} = ‖x‖²_{H¹(M) ⊗̂ L²(N)} + ‖y‖²_{L²(M) ⊗̂ H¹(N)}`

for the representatives `x` and `y` of `w` in the two tensor products
(`TauCeti.Manifold.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq`). This is the scalar
case of the comparison between `H¹` of a product and the common domain of amplified first order
operators on the two factors; the version for sections of vector bundles is not treated here.

## The argument

Choose smooth eigenfunctions `Δ uᵢ = -μᵢ uᵢ` on `M` and `Δ vⱼ = -νⱼ vⱼ` on `N` whose classes form
Hilbert bases `b` of `L²(M)` and `b'` of `L²(N)`
(`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`). The products
`uᵢ ⊠ vⱼ` are eigenfunctions of the Laplacian of `M × N` with eigenvalues `μᵢ + νⱼ`
(`TauCeti.Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul`), and their classes are the images
under `U` of the product basis `bᵢ ⊗ b'ⱼ` of `L²(M) ⊗̂ L²(N)`. In the coordinates
`aᵢⱼ = ⟪bᵢ ⊗ b'ⱼ, f⟫`, the three spaces are described by weighted square summability:

* `U f ∈ H¹(M × N)` iff `∑ (μᵢ + νⱼ + 1) aᵢⱼ² < ∞`
  (`TauCeti.Manifold.SobolevH1.mem_range_toLp_iff_summable`);
* `f ∈ H¹(M) ⊗̂ L²(N)` iff `∑ (μᵢ + 1) aᵢⱼ² < ∞`
  (`ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable`);
* `f ∈ L²(M) ⊗̂ H¹(N)` iff `∑ (νⱼ + 1) aᵢⱼ² < ∞`
  (`ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable`).

Since `μᵢ, νⱼ ≥ 0`, the first weight is at least each of the other two and at most their sum, so the
first condition is the conjunction of the other two. The squared norms are the same weighted sums,
and `(μᵢ + νⱼ + 1) + 1 = (μᵢ + 1) + (νⱼ + 1)` gives the norm identity.

## Main results

* `TauCeti.Manifold.prodL2Equiv`: the unitary `L²(M) ⊗̂ L²(N) ≃ L²(M × N)`, with its values
  `TauCeti.Manifold.prodL2Equiv_coe_tmul` on elementary tensors.
* `TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`: `H¹(M × N)` is the intersection of
  `H¹(M) ⊗̂ L²(N)` and `L²(M) ⊗̂ H¹(N)` inside `L²(M × N) = L²(M) ⊗̂ L²(N)`.
* `TauCeti.Manifold.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq`: the norm of
  `H¹(M × N)` in terms of the norms of the two tensor products.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces), and §VIII.10 (tensor products of
  operators).
* M. Berger, P. Gauduchon, E. Mazet, *Le spectre d'une variété riemannienne*, Lecture Notes in
  Mathematics 194, Springer (1971), Chapter III (the spectrum of a Riemannian product).
-/

public section

noncomputable section

open Bundle MeasureTheory UniformSpace TensorProduct
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

section Continuous

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

variable (I M J N) in
/-- **`L²` of a Riemannian product is the completed tensor product of the `L²` spaces.** The
unitary `L²(M) ⊗̂ L²(N) ≃ L²(M × N)` sending `f ⊗ g` to `(x, y) ↦ f x * g y`: the unitary
`MeasureTheory.Lp.completedTensorProdEquiv` onto `L²` of the product of the volumes, read in `L²`
of the Riemannian volume of `M × N` through `TauCeti.riemannianVolume_prod`. -/
def prodL2Equiv :
    Completion (Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ] Lp ℝ 2 (riemannianVolume J N)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolume (I.prod J) (M × N)) :=
  Lp.completedTensorProdEquiv.trans (castLpₗᵢ riemannianVolume_prod.symm)

/-- `prodL2Equiv` sends `f ⊗ g` to the class of the pointwise product `(x, y) ↦ f x * g y`
(`MeasureTheory.Lp.prodMul`), read in `L²(M × N)`. -/
theorem prodL2Equiv_coe_tmul (f : Lp ℝ 2 (riemannianVolume I M))
    (g : Lp ℝ 2 (riemannianVolume J N)) :
    prodL2Equiv I M J N ((f ⊗ₜ[ℝ] g : Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ]
      Lp ℝ 2 (riemannianVolume J N)) : Completion _) =
      castLpₗᵢ (𝕜 := ℝ) riemannianVolume_prod.symm (Lp.prodMul f g) := by
  rw [prodL2Equiv, LinearIsometryEquiv.trans_apply, Lp.completedTensorProdEquiv_coe_tmul]

end Continuous

namespace SobolevH1

attribute [local instance] instIsContinuousRiemannianBundleOfContMDiffInfty

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [CompactSpace N] [IsManifold J ∞ N]
  [T2Space N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- For nonnegative `μ` and `ν`, the weights `μᵢ + νⱼ + 1` are square summable against `a` exactly
when both `μᵢ + 1` and `νⱼ + 1` are. -/
private theorem summable_add_add_one_mul_sq_iff {ι κ : Type*} {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (a : ι × κ → ℝ) :
    (Summable fun p ↦ (μ p.1 + ν p.2 + 1) * a p ^ 2) ↔
      (Summable fun p ↦ (μ p.1 + 1) * a p ^ 2) ∧ Summable fun p ↦ (ν p.2 + 1) * a p ^ 2 := by
  have hμa (p : ι × κ) : 0 ≤ μ p.1 * a p ^ 2 := mul_nonneg (hμ p.1) (sq_nonneg _)
  have hνa (p : ι × κ) : 0 ≤ ν p.2 * a p ^ 2 := mul_nonneg (hν p.2) (sq_nonneg _)
  -- Split each weighted family into the nonnegative families `μᵢ aᵢⱼ²`, `νⱼ aᵢⱼ²` and `aᵢⱼ²`.
  rw [show (fun p ↦ (μ p.1 + ν p.2 + 1) * a p ^ 2) =
      fun p ↦ (μ p.1 * a p ^ 2 + a p ^ 2) + ν p.2 * a p ^ 2 from funext fun p ↦ by ring,
    show (fun p ↦ (μ p.1 + 1) * a p ^ 2) = fun p ↦ μ p.1 * a p ^ 2 + a p ^ 2 from
      funext fun p ↦ by ring,
    show (fun p ↦ (ν p.2 + 1) * a p ^ 2) = fun p ↦ ν p.2 * a p ^ 2 + a p ^ 2 from
      funext fun p ↦ by ring,
    summable_add_iff_of_nonneg (fun p ↦ add_nonneg (hμa p) (sq_nonneg _)) hνa,
    summable_add_iff_of_nonneg hμa fun p ↦ sq_nonneg _,
    summable_add_iff_of_nonneg hνa fun p ↦ sq_nonneg _]
  tauto

/-- The data of the argument: smooth eigenbases of the two factors, and the product basis of
`L²(M × N)` given by the products of the eigenfunctions, which is the image of the tensor product
basis under the unitary `L²(M) ⊗̂ L²(N) ≃ L²(M × N)`. -/
private theorem exists_eigenbasis_prod :
    ∃ (ι : Set (Lp ℝ 2 (riemannianVolume I M))) (κ : Set (Lp ℝ 2 (riemannianVolume J N)))
      (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M)))
      (b' : HilbertBasis κ ℝ (Lp ℝ 2 (riemannianVolume J N))) (μ : ι → ℝ) (ν : κ → ℝ)
      (u : ι → SobolevH1 I M) (v : κ → SobolevH1 J N)
      (w : ι × κ → SobolevH1 (I.prod J) (M × N)),
      (∀ i, toLp (u i) = b i) ∧ (∀ i, u i ∈ weakEigenspace I M (μ i)) ∧ (∀ i, 0 ≤ μ i) ∧
      (∀ j, toLp (v j) = b' j) ∧ (∀ j, v j ∈ weakEigenspace J N (ν j)) ∧ (∀ j, 0 ≤ ν j) ∧
      (∀ p, toLp (w p) = (b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) p) ∧
      ∀ p, w p ∈ weakEigenspace (I.prod J) (M × N) (μ p.1 + ν p.2) := by
  obtain ⟨s, b, μ, u, hb, hu, hμ, hμ₀, -⟩ :=
    exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul (I := I) (M := M)
  obtain ⟨t, b', ν, v, hb', hv, hν, hν₀, -⟩ :=
    exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul (I := J) (M := N)
  refine ⟨s, t, b, b', μ, ν, fun i ↦ ofSmooth (u i), fun j ↦ ofSmooth (v j),
    fun p ↦ ofSmooth ((u p.1).comp ContMDiffMap.fst * (v p.2).comp ContMDiffMap.snd),
    fun i ↦ by rw [hu, hb], fun i ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (hμ i),
    hμ₀, fun j ↦ by rw [hv, hb'],
    fun j ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (hν j), hν₀, fun p ↦ ?_,
    fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))⟩
  rw [toLp_ofSmooth_prod_mul, hu, hv, HilbertBasis.mapₗᵢ_apply,
    HilbertBasis.tensorProduct_apply', prodL2Equiv_coe_tmul, hb, hb']

/-- **`H¹` of a product is the intersection of two tensor products.** Let `M` and `N` be closed
manifolds with smooth Riemannian metrics, and identify `L²(M × N)` with the completed Hilbert
tensor product `L²(M) ⊗̂ L²(N)` through the unitary `U = prodL2Equiv I M J N` sending `f ⊗ g` to
`(x, y) ↦ f x * g y`. Then `U f` lies in `H¹(M × N)` if and only if `f` lies both in
`H¹(M) ⊗̂ L²(N)` and in `L²(M) ⊗̂ H¹(N)`, the images of the amplifications of the inclusions
`H¹ → L²` of the factors. -/
theorem mem_range_toLp_prod_iff
    (f : Completion (Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ] Lp ℝ 2 (riemannianVolume J N))) :
    prodL2Equiv I M J N f ∈ Set.range (toLp : SobolevH1 (I.prod J) (M × N) →L[ℝ] _) ↔
      f ∈ Set.range ((toLp : SobolevH1 I M →L[ℝ] _).rTensorCompletion
          (Lp ℝ 2 (riemannianVolume J N))) ∧
        f ∈ Set.range ((toLp : SobolevH1 J N →L[ℝ] _).lTensorCompletion
          (Lp ℝ 2 (riemannianVolume I M))) := by
  obtain ⟨ι, κ, b, b', μ, ν, u, v, w, hu, hμ, hμ₀, hv, hν, hν₀, hw, hwμ⟩ :=
    exists_eigenbasis_prod (I := I) (M := M) (J := J) (N := N)
  -- All three conditions are weighted square summability of the coordinates `⟪bᵢ ⊗ b'ⱼ, f⟫`.
  have h := mem_range_toLp_iff_summable hw hwμ (f := prodL2Equiv I M J N f)
  simp only [HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.inner_map_map] at h
  rw [h, summable_add_add_one_mul_sq_iff hμ₀ hν₀,
    ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable b' hu
      fun i ↦ inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i),
    ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable b hv
      fun j ↦ inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hν j)]

/-- **The norm of `H¹` of a product.** Let `M` and `N` be closed manifolds with smooth Riemannian
metrics, and identify `L²(M × N)` with `L²(M) ⊗̂ L²(N)` through the unitary
`U = prodL2Equiv I M J N` sending `f ⊗ g` to `(x, y) ↦ f x * g y`. If `w ∈ H¹(M × N)` has the
representatives `x ∈ H¹(M) ⊗̂ L²(N)` and `y ∈ L²(M) ⊗̂ H¹(N)`, then
`‖w‖²_{H¹} + ‖w‖²_{L²} = ‖x‖² + ‖y‖²`. -/
theorem norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq (w : SobolevH1 (I.prod J) (M × N))
    {x : Completion (SobolevH1 I M ⊗[ℝ] Lp ℝ 2 (riemannianVolume J N))}
    {y : Completion (Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ] SobolevH1 J N)}
    (hx : prodL2Equiv I M J N ((toLp : SobolevH1 I M →L[ℝ] _).rTensorCompletion _ x) = toLp w)
    (hy : prodL2Equiv I M J N ((toLp : SobolevH1 J N →L[ℝ] _).lTensorCompletion _ y) = toLp w) :
    ‖w‖ ^ 2 + ‖toLp w‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  obtain ⟨ι, κ, b, b', μ, ν, u, v, e, hu, hμ, -, hv, hν, -, he, heμ⟩ :=
    exists_eigenbasis_prod (I := I) (M := M) (J := J) (N := N)
  set B := (b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N)
  -- The coordinates of `w` in the product eigenbasis are those of `x` and of `y`.
  have hxB (p : ι × κ) : ⟪B p, toLp w⟫_ℝ =
      ⟪b.tensorProduct b' p, (toLp : SobolevH1 I M →L[ℝ] _).rTensorCompletion _ x⟫_ℝ := by
    rw [← hx, HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.inner_map_map]
  have hyB (p : ι × κ) : ⟪B p, toLp w⟫_ℝ =
      ⟪b.tensorProduct b' p, (toLp : SobolevH1 J N →L[ℝ] _).lTensorCompletion _ y⟫_ℝ := by
    rw [← hy, HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.inner_map_map]
  have hw := hasSum_norm_sq he heμ w
  have hL2 : HasSum (fun p ↦ ⟪B p, toLp w⟫_ℝ ^ 2) (‖toLp w‖ ^ 2) := by
    simpa only [real_inner_comm (toLp w), ← sq, real_inner_self_eq_norm_sq] using
      B.hasSum_inner_mul_inner (toLp w) (toLp w)
  have hxs := ContinuousLinearMap.hasSum_mul_inner_sq_rTensorCompletion b' hu
    (fun i ↦ inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i)) toLp_injective x
  have hys := ContinuousLinearMap.hasSum_mul_inner_sq_lTensorCompletion b hv
    (fun j ↦ inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hν j)) toLp_injective y
  simp only [← hxB] at hxs
  simp only [← hyB] at hys
  refine (hw.add hL2).unique ?_
  convert hxs.add hys using 2 with p
  ring

end SobolevH1

end TauCeti.Manifold
