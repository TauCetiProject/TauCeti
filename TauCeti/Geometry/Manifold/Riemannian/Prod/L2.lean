/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.InnerProductSpace.L2.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Volume
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

/-!
# `L²` of a Riemannian product as a completed tensor product

Let `M` and `N` be second countable manifolds with continuous Riemannian metrics, and give `M × N`
the product metric. The space `L²(M × N)` of the Riemannian volume is the completed Hilbert tensor
product `L²(M) ⊗̂ L²(N)`, through the unitary sending `f ⊗ g` to `(x, y) ↦ f x * g y`: the unitary
`MeasureTheory.Lp.completedTensorProdEquiv` onto `L²` of the product of the volumes, read in
`L²(M × N)` through the equality `TauCeti.riemannianVolume_prod` of the Riemannian volume of
`M × N` with the product of the volumes.

## Main results

* `TauCeti.Manifold.prodL2Equiv`: the unitary `L²(M) ⊗̂ L²(N) ≃ L²(M × N)`.
* `TauCeti.Manifold.prodL2Equiv_coe_tmul`, `TauCeti.Manifold.prodL2Equiv_symm_cast_prodMul`: its
  values on elementary tensors, and those of its inverse on pointwise products.
* `TauCeti.Manifold.prodL2Equiv_rTensorCompletion_symm_projection_coe_finset`,
  `TauCeti.Manifold.prodL2Equiv_lTensorCompletion_symm_projection_coe_finset`: the amplifications
  `S ⊗ 1` and `1 ⊗ S'`, read on `L²(M × N)`, composed with the projection onto finitely many
  vectors `(x, y) ↦ bᵢ x * b'ⱼ y` of the product of Hilbert bases `b` and `b'` of the factors, are
  finite sums of rank-one operators.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces).
-/

public section

noncomputable section

open Bundle MeasureTheory UniformSpace TensorProduct
open scoped Manifold InnerProductSpace

namespace TauCeti.Manifold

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
@[simp]
theorem prodL2Equiv_coe_tmul (f : Lp ℝ 2 (riemannianVolume I M))
    (g : Lp ℝ 2 (riemannianVolume J N)) :
    prodL2Equiv I M J N ((f ⊗ₜ[ℝ] g : Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ]
      Lp ℝ 2 (riemannianVolume J N)) : Completion _) =
      castLpₗᵢ (𝕜 := ℝ) riemannianVolume_prod.symm (Lp.prodMul f g) := by
  rw [prodL2Equiv, LinearIsometryEquiv.trans_apply, Lp.completedTensorProdEquiv_coe_tmul]

/-- The inverse of `prodL2Equiv` sends the class of the pointwise product `(x, y) ↦ f x * g y`,
read in `L²(M × N)`, back to `f ⊗ g`. The left-hand side is the `simp` normal form
(`TauCeti.castLpₗᵢ_apply`) of `(prodL2Equiv I M J N).symm (castLpₗᵢ _ (Lp.prodMul f g))`. -/
@[simp]
theorem prodL2Equiv_symm_cast_prodMul (f : Lp ℝ 2 (riemannianVolume I M))
    (g : Lp ℝ 2 (riemannianVolume J N)) :
    (prodL2Equiv I M J N).symm
        (cast (congrArg (fun m : Measure (M × N) => (Lp ℝ 2 m : Type _)) riemannianVolume_prod.symm)
          (Lp.prodMul f g)) =
      ((f ⊗ₜ[ℝ] g : Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ] Lp ℝ 2 (riemannianVolume J N)) :
        Completion _) := by
  rw [← castLpₗᵢ_apply (𝕜 := ℝ), LinearIsometryEquiv.symm_apply_eq, prodL2Equiv_coe_tmul]

section Amplification

variable {ι κ : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M)))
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

end TauCeti.Manifold
