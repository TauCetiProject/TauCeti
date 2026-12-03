/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Prod.L2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Truncation

/-!
# Spectral truncation of the Laplacian of a closed product

Let `M` and `N` be closed manifolds with smooth Riemannian metrics, and give `M × N` the product
metric. Let `uᵢ` and `vⱼ` be smooth eigenfunctions, `Δ uᵢ = -μᵢ uᵢ` and `Δ vⱼ = -νⱼ vⱼ`, whose
classes form Hilbert bases `b` of `L²(M)` and `b'` of `L²(N)`. The classes of the products
`uᵢ ⊠ vⱼ : (x, y) ↦ uᵢ x * vⱼ y` form the Hilbert basis

`B = (b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N)`

of `L²(M × N)`, the image of the product basis of `L²(M) ⊗̂ L²(N)`, and `uᵢ ⊠ vⱼ` is an
eigenfunction of `-Δ` on `M × N` with eigenvalue `μᵢ + νⱼ`
(`TauCeti.Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul`).
Since the rough Laplacian of the flat connection on the trivial line bundle is `-Δ`, the shifted
connection Laplacians `L = 1 + ∇*∇` of `M`, `N` and `M × N` have the eigenvalues `1 + μᵢ`, `1 + νⱼ`
and `(1 + μᵢ) + (1 + νⱼ) - 1 = μᵢ + νⱼ + 1` in these bases. The spectral truncation of the product
Laplacian at `R²` is the projection

`Π_R = B.projection {(i, j) | μᵢ + νⱼ + 1 ≤ R²}`

onto the products of eigenfunctions with eigenvalue of `L_{M × N}` at most `R²`. This file shows:

* `Π_R` has finite rank
  (`TauCeti.Manifold.SobolevH1.hasFiniteRange_projection_setOf_add_add_one_le`);
* every bounded operator `T` on `L²(M × N)` is approximated by `T ∘ Π_R` in the operator norm from
  `H¹(M × N)` to the target, `‖T ∘ J - T ∘ Π_R ∘ J‖ ≤ ‖T‖ / R`, where `J : H¹(M × N) → L²(M × N)`
  is the value map
  (`TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_prod_comp_toLp_le`);
* for the amplification `S ⊗ 1` of a bounded operator `S` on `L²(M)`, read on `L²(M × N)` through
  the unitary `L²(M) ⊗̂ L²(N) ≃ L²(M × N)`, the truncation `(S ⊗ 1) ∘ Π_R` is the finite sum of
  rank-one operators `f ↦ ⟪uᵢ ⊠ vⱼ, f⟫ (S uᵢ) ⊠ vⱼ` over the pairs kept by `Π_R`
  (`TauCeti.Manifold.prodL2Equiv_rTensorCompletion_symm_projection_coe_finset`), and likewise for
  `1 ⊗ S'` (`TauCeti.Manifold.prodL2Equiv_lTensorCompletion_symm_projection_coe_finset`).
  Informally, when every `S uᵢ` is smooth, as for a smoothing operator `S`, such a finite sum is the
  integral operator with the smooth kernel `∑ (S uᵢ)(x) vⱼ(y) uᵢ(x') vⱼ(y')`; that integral
  representation is not formalized here.

Together these approximate the bounded amplified terms `S ⊗ 1` and `1 ⊗ S'` of an operator on
`M × N`, in the norm of `H¹(M × N) → L²(M × N)`, by finite-rank operators built from finitely many
products of eigenfunctions, with error at most `‖S‖ / R`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (the product of two elliptic operators).
* M. Berger, P. Gauduchon, E. Mazet, *Le spectre d'une variété riemannienne*, Lecture Notes in
  Mathematics 194, Springer (1971), Chapter III (the spectrum of a Riemannian product).
-/

public section

open Bundle MeasureTheory UniformSpace TensorProduct
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold

/-! ### Amplifications on the product basis -/

section Amplification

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
  {ι κ : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M)))
  (b' : HilbertBasis κ ℝ (Lp ℝ 2 (riemannianVolume J N)))

/-- **The amplification `S ⊗ 1` on a finite product-basis projection.** Let `b` and `b'` be Hilbert
bases of `L²(M)` and `L²(N)`, and `B` the Hilbert basis of `L²(M × N)` of the products
`(x, y) ↦ bᵢ x * b'ⱼ y`. For a bounded operator `S` on `L²(M)`, the amplification `S ⊗ 1` read on
`L²(M × N)` and composed with the projection onto `B p`, `p ∈ s`, for a finite set `s` of pairs, is
the finite sum of the rank-one operators `f ↦ ⟪B p, f⟫ (S bᵢ) ⊠ b'ⱼ`. -/
theorem prodL2Equiv_rTensorCompletion_symm_projection_coe_finset
    (S : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) (s : Finset (ι × κ))
    (f : Lp ℝ 2 (riemannianVolume (I.prod J) (M × N))) :
    prodL2Equiv I M J N (S.rTensorCompletion _ ((prodL2Equiv I M J N).symm
        ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) |>.projection s f))) =
      ∑ p ∈ s, ⟪(b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) p, f⟫_ℝ •
        castLpₗᵢ (𝕜 := ℝ) riemannianVolume_prod.symm (Lp.prodMul (S (b p.1)) (b' p.2)) := by
  simp only [HilbertBasis.projection_eq_sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
  rw [HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply,
    HilbertBasis.tensorProduct_apply', ContinuousLinearMap.rTensorCompletion_tmul,
    prodL2Equiv_coe_tmul]

/-- **The amplification `1 ⊗ S'` on a finite product-basis projection.** Let `b` and `b'` be Hilbert
bases of `L²(M)` and `L²(N)`, and `B` the Hilbert basis of `L²(M × N)` of the products
`(x, y) ↦ bᵢ x * b'ⱼ y`. For a bounded operator `S'` on `L²(N)`, the amplification `1 ⊗ S'` read on
`L²(M × N)` and composed with the projection onto `B p`, `p ∈ s`, for a finite set `s` of pairs, is
the finite sum of the rank-one operators `f ↦ ⟪B p, f⟫ bᵢ ⊠ (S' b'ⱼ)`. -/
theorem prodL2Equiv_lTensorCompletion_symm_projection_coe_finset
    (S' : Lp ℝ 2 (riemannianVolume J N) →L[ℝ] Lp ℝ 2 (riemannianVolume J N))
    (s : Finset (ι × κ)) (f : Lp ℝ 2 (riemannianVolume (I.prod J) (M × N))) :
    prodL2Equiv I M J N (S'.lTensorCompletion _ ((prodL2Equiv I M J N).symm
        ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) |>.projection s f))) =
      ∑ p ∈ s, ⟪(b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) p, f⟫_ℝ •
        castLpₗᵢ (𝕜 := ℝ) riemannianVolume_prod.symm (Lp.prodMul (b p.1) (S' (b' p.2))) := by
  simp only [HilbertBasis.projection_eq_sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
  rw [HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply,
    HilbertBasis.tensorProduct_apply', ContinuousLinearMap.lTensorCompletion_tmul,
    prodL2Equiv_coe_tmul]

end Amplification

/-! ### Spectral truncation of the product Laplacian -/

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
  {ι κ : Type*} {b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M))}
  {b' : HilbertBasis κ ℝ (Lp ℝ 2 (riemannianVolume J N))}
  {u : ι → C^∞⟮I, M; ℝ⟯} {v : κ → C^∞⟮J, N; ℝ⟯} {μ : ι → ℝ} {ν : κ → ℝ}

/-- The products `uᵢ ⊠ vⱼ` of smooth eigenfunctions are weak eigenfunctions on `M × N`, with
eigenvalues `μᵢ + νⱼ`, whose classes are the vectors of the product basis of `L²(M × N)`. -/
private theorem toLp_ofSmooth_prod_mul_eq_and_mem_weakEigenspace
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (p : ι × κ) :
    toLp (ofSmooth ((u p.1).comp ContMDiffMap.fst * (v p.2).comp ContMDiffMap.snd)) =
        (b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) p ∧
      ofSmooth ((u p.1).comp ContMDiffMap.fst * (v p.2).comp ContMDiffMap.snd) ∈
        weakEigenspace (I.prod J) (M × N) (μ p.1 + ν p.2) := by
  refine ⟨?_, ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
    (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2))⟩
  rw [toLp_ofSmooth_prod_mul, hu, hv, HilbertBasis.mapₗᵢ_apply,
    HilbertBasis.tensorProduct_apply', prodL2Equiv_coe_tmul]

/-- **The spectral truncation of the product Laplacian has finite rank.** Let `uᵢ` and `vⱼ` be
smooth eigenfunctions, `Δ uᵢ = -μᵢ uᵢ` and `Δ vⱼ = -νⱼ vⱼ`, whose classes form Hilbert bases `b` of
`L²(M)` and `b'` of `L²(N)`. In the product basis `B` of `L²(M × N)`, the projection onto the
products `uᵢ ⊠ vⱼ` with `μᵢ + νⱼ + 1 ≤ C` has finite rank. -/
theorem hasFiniteRange_projection_setOf_add_add_one_le (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    (C : ℝ) :
    ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) |>.projection
        {p | μ p.1 + ν p.2 + 1 ≤ C} :
      Lp ℝ 2 (riemannianVolume (I.prod J) (M × N)) →ₗ[ℝ]
        Lp ℝ 2 (riemannianVolume (I.prod J) (M × N))).HasFiniteRange := by
  have h1 := fun p ↦ (toLp_ofSmooth_prod_mul_eq_and_mem_weakEigenspace hu hμ hv hν p).1
  have h2 := fun p ↦ (toLp_ofSmooth_prod_mul_eq_and_mem_weakEigenspace hu hμ hv hν p).2
  exact hasFiniteRange_projection_setOf_add_one_le (μ := fun p ↦ μ p.1 + ν p.2) h1 h2 C

/-- **The spectral truncation estimate on a closed product.** Let `uᵢ` and `vⱼ` be smooth
eigenfunctions, `Δ uᵢ = -μᵢ uᵢ` and `Δ vⱼ = -νⱼ vⱼ`, whose classes form Hilbert bases `b` of `L²(M)`
and `b'` of `L²(N)`, and let `Π_R = B.projection {(i, j) | μᵢ + νⱼ + 1 ≤ R²}` be the spectral
truncation at `R²` of the shifted Laplacian of `M × N` in the product basis `B` of `L²(M × N)`.
For every bounded operator `T` on `L²(M × N)` and `R > 0`,

`‖T ∘ J - T ∘ Π_R ∘ J‖ ≤ ‖T‖ / R`

in the operator norm from `H¹(M × N)`, where `J : H¹(M × N) → L²(M × N)` is the value map. -/
theorem norm_comp_toLp_sub_comp_projection_prod_comp_toLp_le
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i) (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i)
    (hv : ∀ j, toLp (ofSmooth (v j)) = b' j)
    (hν : ∀ j, smoothLaplaceBeltrami J N (v j) = -ν j • v j)
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Lp ℝ 2 (riemannianVolume (I.prod J) (M × N)) →L[ℝ] X) {R : ℝ} (hR : 0 < R) :
    ‖T ∘L toLp - T ∘L ((b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) |>.projection
        {p | μ p.1 + ν p.2 + 1 ≤ R ^ 2}) ∘L
        (toLp : SobolevH1 (I.prod J) (M × N) →L[ℝ] _)‖ ≤ ‖T‖ / R := by
  have h1 := fun p ↦ (toLp_ofSmooth_prod_mul_eq_and_mem_weakEigenspace hu hμ hv hν p).1
  have h2 := fun p ↦ (toLp_ofSmooth_prod_mul_eq_and_mem_weakEigenspace hu hμ hv hν p).2
  have h := norm_comp_toLp_sub_comp_projection_comp_toLp_le (μ := fun p ↦ μ p.1 + ν p.2) h1 h2 T hR
  exact h

end SobolevH1

end TauCeti.Manifold
