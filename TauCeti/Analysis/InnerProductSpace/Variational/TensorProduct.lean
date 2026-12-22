/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Kernel
public import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Energy spaces of completed tensor products in an eigenbasis

Let `J : V →L[ℝ] H` be a continuous linear map between real inner product spaces, and suppose `H`
has a Hilbert basis `b` of images `b i = J (u i)` of vectors `u i : V` that are variational
eigenvectors of the inner product of `V`,

`⟪u i, v⟫_V = k i ⟪J (u i), J v⟫_H` for every `v : V`.

The model is the inclusion `J : H¹(M) → L²(M)` of a closed Riemannian manifold, with `u i`
eigenfunctions of the Laplacian `Δ⁺ = -div grad` with eigenvalues `μ i` and `k i = μ i + 1`. By
`IsCoercive.mem_range_iff_summable_mul_inner_sq`, the range of `J` is then the set of `h : H` whose
coordinates satisfy `∑ k i ⟪b i, h⟫² < ∞`.

This file shows that the amplification `J ⊗ 1 : V ⊗̂ W → H ⊗̂ W` to completed Hilbert tensor
products (`ContinuousLinearMap.rTensorCompletion`) has the same description in the product basis
`b i ⊗ c j` of `H ⊗̂ W`, for any Hilbert basis `c` of `W`: the pure tensors `u i ⊗ y` are again
variational eigenvectors, `⟪u i ⊗ y, w⟫ = k i ⟪b i ⊗ y, (J ⊗ 1) w⟫`
(`ContinuousLinearMap.inner_coe_tmul_eq_mul_inner_rTensorCompletion`), so

`h ∈ range (J ⊗ 1) ↔ ∑ k i ⟪b i ⊗ c j, h⟫² < ∞`

(`ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable`), and for injective `J` the norm of
`V ⊗̂ W` is `‖w‖² = ∑ k i ⟪b i ⊗ c j, (J ⊗ 1) w⟫²`
(`ContinuousLinearMap.hasSum_mul_inner_sq_rTensorCompletion`). The same holds for `1 ⊗ J`, in the
product basis `c j ⊗ b i` of `W ⊗̂ H`, with the weights `k i` on the index `i` of the second factor
(`ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable`,
`ContinuousLinearMap.hasSum_mul_inner_sq_lTensorCompletion`).

For `J : H¹(M) → L²(M)` this describes `H¹(M) ⊗̂ L²(N)` inside `L²(M) ⊗̂ L²(N) = L²(M × N)`, the
functions with one derivative in the `M`-direction. Intersecting with `L²(M) ⊗̂ H¹(N)` gives
`H¹(M × N)` (`TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`), with
`‖w‖²_{H¹} + ‖w‖²_{L²} = ‖x‖² + ‖y‖²` for its two representatives `x` and `y`
(`TauCeti.Manifold.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq`).

## Main results

* `ContinuousLinearMap.inner_coe_tmul_eq_mul_inner_rTensorCompletion`,
  `ContinuousLinearMap.inner_coe_tmul_eq_mul_inner_lTensorCompletion`: pure tensors of a
  variational eigenvector and any vector are variational eigenvectors of the amplification.
* `ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable`,
  `ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable`: the range of the amplification
  in the product basis.
* `ContinuousLinearMap.hasSum_mul_inner_sq_rTensorCompletion`,
  `ContinuousLinearMap.hasSum_mul_inner_sq_lTensorCompletion`: for injective `J`, the norm of the
  completed tensor product in the product basis.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces and their orthonormal bases).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.5.1, Theorem 1 (eigenfunction
  expansions in the energy space).
-/

public section

noncomputable section

open UniformSpace TensorProduct TauCeti
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {J : V →L[ℝ] H} {ι κ : Type*} {b : HilbertBasis ι ℝ H} {u : ι → V} {k : ι → ℝ}

section rTensor

/-! ### Amplification on the left factor -/

/-- **Pure tensors of variational eigenvectors.** If `⟪u, v⟫ = k ⟪J u, J v⟫` for every `v : V`,
then `⟪u ⊗ y, w⟫ = k ⟪J u ⊗ y, (J ⊗ 1) w⟫` for every `y : W` and every `w` in the completed tensor
product `V ⊗̂ W`. -/
theorem inner_coe_tmul_eq_mul_inner_rTensorCompletion {u : V} {k : ℝ}
    (hu : ∀ v, ⟪u, v⟫_ℝ = k * ⟪J u, J v⟫_ℝ) (y : W) (w : Completion (V ⊗[ℝ] W)) :
    ⟪((u ⊗ₜ[ℝ] y : V ⊗[ℝ] W) : Completion (V ⊗[ℝ] W)), w⟫_ℝ =
      k * ⟪((J u ⊗ₜ[ℝ] y : H ⊗[ℝ] W) : Completion (H ⊗[ℝ] W)), J.rTensorCompletion W w⟫_ℝ := by
  -- Both sides are continuous linear in `w`, and they agree on pure tensors.
  have h : innerSL ℝ ((u ⊗ₜ[ℝ] y : V ⊗[ℝ] W) : Completion (V ⊗[ℝ] W)) =
      k • (innerSL ℝ ((J u ⊗ₜ[ℝ] y : H ⊗[ℝ] W) : Completion (H ⊗[ℝ] W))).comp
        (J.rTensorCompletion W) :=
    completion_ext fun x z ↦ by
      simp only [innerSL_apply_apply, Completion.inner_coe, inner_tmul, smul_apply, comp_apply,
        rTensorCompletion_tmul, smul_eq_mul, hu x]
      ring
  simpa using congr($h w)

variable (c : HilbertBasis κ ℝ W) (hJu : ∀ i, J (u i) = b i)
  (hu : ∀ i v, ⟪u i, v⟫_ℝ = k i * ⟪J (u i), J v⟫_ℝ)
include hJu hu

omit hJu in
/-- The pure tensors `u i ⊗ c j` are variational eigenvectors of `J ⊗ 1`. -/
private theorem inner_coe_tmul_eq_mul_inner_tensorProduct_rTensorCompletion (p : ι × κ)
    (w : Completion (V ⊗[ℝ] W)) :
    innerSL ℝ ((u p.1 ⊗ₜ[ℝ] c p.2 : V ⊗[ℝ] W) : Completion (V ⊗[ℝ] W)) w =
      k p.1 * ⟪J.rTensorCompletion W ((u p.1 ⊗ₜ[ℝ] c p.2 : V ⊗[ℝ] W) : Completion (V ⊗[ℝ] W)),
        J.rTensorCompletion W w⟫_ℝ := by
  rw [innerSL_apply_apply, inner_coe_tmul_eq_mul_inner_rTensorCompletion (hu p.1),
    rTensorCompletion_tmul]

/-- **The range of an amplification in the product basis.** If the images `b i = J (u i)` of
variational eigenvectors `⟪u i, v⟫ = k i ⟪J (u i), J v⟫` form a Hilbert basis of `H`, then for every
Hilbert basis `c` of `W`, a vector `h` of `H ⊗̂ W` lies in the range of `J ⊗ 1` if and only if its
coordinates in the basis `b i ⊗ c j` satisfy `∑ k i ⟪b i ⊗ c j, h⟫² < ∞`. -/
theorem mem_range_rTensorCompletion_iff_summable {h : Completion (H ⊗[ℝ] W)} :
    h ∈ Set.range (J.rTensorCompletion W) ↔
      Summable fun p : ι × κ ↦ k p.1 * ⟪b.tensorProduct c p, h⟫_ℝ ^ 2 :=
  isCoercive_innerSL.mem_range_iff_summable_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (fun p ↦ by rw [rTensorCompletion_tmul, hJu, HilbertBasis.tensorProduct_apply'])
    (inner_coe_tmul_eq_mul_inner_tensorProduct_rTensorCompletion c hu)

/-- **The norm of `V ⊗̂ W` in the product basis.** If `J` is injective and the images
`b i = J (u i)` of variational eigenvectors `⟪u i, v⟫ = k i ⟪J (u i), J v⟫` form a Hilbert basis of
`H`, then `‖w‖² = ∑ k i ⟪b i ⊗ c j, (J ⊗ 1) w⟫²` for every `w : V ⊗̂ W` and every Hilbert basis `c`
of `W`. -/
theorem hasSum_mul_inner_sq_rTensorCompletion [CompleteSpace V] [CompleteSpace H]
    (hJ : Function.Injective J) (w : Completion (V ⊗[ℝ] W)) :
    HasSum (fun p : ι × κ ↦ k p.1 * ⟪b.tensorProduct c p, J.rTensorCompletion W w⟫_ℝ ^ 2)
      (‖w‖ ^ 2) := by
  have h := isCoercive_innerSL.hasSum_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (rTensorCompletion_injective hJ)
    (fun p ↦ by rw [rTensorCompletion_tmul, hJu, HilbertBasis.tensorProduct_apply'])
    (inner_coe_tmul_eq_mul_inner_tensorProduct_rTensorCompletion c hu) w
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h

end rTensor

section lTensor

/-! ### Amplification on the right factor -/

/-- **Pure tensors of variational eigenvectors.** If `⟪u, v⟫ = k ⟪J u, J v⟫` for every `v : V`,
then `⟪x ⊗ u, w⟫ = k ⟪x ⊗ J u, (1 ⊗ J) w⟫` for every `x : W` and every `w` in the completed tensor
product `W ⊗̂ V`. -/
theorem inner_coe_tmul_eq_mul_inner_lTensorCompletion {u : V} {k : ℝ}
    (hu : ∀ v, ⟪u, v⟫_ℝ = k * ⟪J u, J v⟫_ℝ) (x : W) (w : Completion (W ⊗[ℝ] V)) :
    ⟪((x ⊗ₜ[ℝ] u : W ⊗[ℝ] V) : Completion (W ⊗[ℝ] V)), w⟫_ℝ =
      k * ⟪((x ⊗ₜ[ℝ] J u : W ⊗[ℝ] H) : Completion (W ⊗[ℝ] H)), J.lTensorCompletion W w⟫_ℝ := by
  -- Both sides are continuous linear in `w`, and they agree on pure tensors.
  have h : innerSL ℝ ((x ⊗ₜ[ℝ] u : W ⊗[ℝ] V) : Completion (W ⊗[ℝ] V)) =
      k • (innerSL ℝ ((x ⊗ₜ[ℝ] J u : W ⊗[ℝ] H) : Completion (W ⊗[ℝ] H))).comp
        (J.lTensorCompletion W) :=
    completion_ext fun y z ↦ by
      simp only [innerSL_apply_apply, Completion.inner_coe, inner_tmul, smul_apply, comp_apply,
        lTensorCompletion_tmul, smul_eq_mul, hu z]
      ring
  simpa using congr($h w)

variable (c : HilbertBasis κ ℝ W) (hJu : ∀ i, J (u i) = b i)
  (hu : ∀ i v, ⟪u i, v⟫_ℝ = k i * ⟪J (u i), J v⟫_ℝ)
include hJu hu

omit hJu in
/-- The pure tensors `c j ⊗ u i` are variational eigenvectors of `1 ⊗ J`. -/
private theorem inner_coe_tmul_eq_mul_inner_tensorProduct_lTensorCompletion (p : κ × ι)
    (w : Completion (W ⊗[ℝ] V)) :
    innerSL ℝ ((c p.1 ⊗ₜ[ℝ] u p.2 : W ⊗[ℝ] V) : Completion (W ⊗[ℝ] V)) w =
      k p.2 * ⟪J.lTensorCompletion W ((c p.1 ⊗ₜ[ℝ] u p.2 : W ⊗[ℝ] V) : Completion (W ⊗[ℝ] V)),
        J.lTensorCompletion W w⟫_ℝ := by
  rw [innerSL_apply_apply, inner_coe_tmul_eq_mul_inner_lTensorCompletion (hu p.2),
    lTensorCompletion_tmul]

/-- **The range of an amplification in the product basis.** If the images `b i = J (u i)` of
variational eigenvectors `⟪u i, v⟫ = k i ⟪J (u i), J v⟫` form a Hilbert basis of `H`, then for every
Hilbert basis `c` of `W`, a vector `h` of `W ⊗̂ H` lies in the range of `1 ⊗ J` if and only if its
coordinates in the basis `c j ⊗ b i` satisfy `∑ k i ⟪c j ⊗ b i, h⟫² < ∞`. -/
theorem mem_range_lTensorCompletion_iff_summable {h : Completion (W ⊗[ℝ] H)} :
    h ∈ Set.range (J.lTensorCompletion W) ↔
      Summable fun p : κ × ι ↦ k p.2 * ⟪c.tensorProduct b p, h⟫_ℝ ^ 2 :=
  isCoercive_innerSL.mem_range_iff_summable_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (fun p ↦ by rw [lTensorCompletion_tmul, hJu, HilbertBasis.tensorProduct_apply'])
    (inner_coe_tmul_eq_mul_inner_tensorProduct_lTensorCompletion c hu)

/-- **The norm of `W ⊗̂ V` in the product basis.** If `J` is injective and the images
`b i = J (u i)` of variational eigenvectors `⟪u i, v⟫ = k i ⟪J (u i), J v⟫` form a Hilbert basis of
`H`, then `‖w‖² = ∑ k i ⟪c j ⊗ b i, (1 ⊗ J) w⟫²` for every `w : W ⊗̂ V` and every Hilbert basis `c`
of `W`. -/
theorem hasSum_mul_inner_sq_lTensorCompletion [CompleteSpace V] [CompleteSpace H]
    (hJ : Function.Injective J) (w : Completion (W ⊗[ℝ] V)) :
    HasSum (fun p : κ × ι ↦ k p.2 * ⟪c.tensorProduct b p, J.lTensorCompletion W w⟫_ℝ ^ 2)
      (‖w‖ ^ 2) := by
  have h := isCoercive_innerSL.hasSum_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (lTensorCompletion_injective hJ)
    (fun p ↦ by rw [lTensorCompletion_tmul, hJu, HilbertBasis.tensorProduct_apply'])
    (inner_coe_tmul_eq_mul_inner_tensorProduct_lTensorCompletion c hu) w
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h

end lTensor

end ContinuousLinearMap
