/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.HomogeneousExtend
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# Diagonal operators on tensor products of graded modules

Let `M` be a module graded by `ι` and `N` a module graded by `κ`, and let `c : ι → κ → R`. The
operator `InternalGrading.tensorScale` on `M ⊗ N` multiplies `M_p ⊗ N_q` by `c p q`. When the values
of `c` are units it is invertible (`InternalGrading.tensorScaleEquiv`). For a bicharacter `c` of the
weight lattice of a quantum group it is the diagonal part of the braiding of weight modules.

## Main definitions

* `TauCeti.InternalGrading.scale`, `TauCeti.InternalGrading.scaleEquiv`: the operator on `M` which
  multiplies `M_p` by `c p`.
* `TauCeti.InternalGrading.tensorScale`, `TauCeti.InternalGrading.tensorScaleEquiv`: the operator on
  `M ⊗ N` which multiplies `M_p ⊗ N_q` by `c p q`.

## Main results

* `TauCeti.InternalGrading.tensorProduct_linearMap_ext`: linear maps on `M ⊗ N` agree if they agree
  on tensors of homogeneous elements.
* `TauCeti.InternalGrading.scale_comp_scale` and
  `TauCeti.InternalGrading.tensorScale_comp_tensorScale`: the operators for `c` and `d` compose to
  the operator for the pointwise product.
-/

public section

open DirectSum TensorProduct

namespace TauCeti.InternalGrading

variable {R M N P ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] [DecidableEq ι] [DecidableEq κ]

/-- Linear maps on a tensor product of graded modules agree if they agree on tensors of homogeneous
elements. -/
theorem tensorProduct_linearMap_ext (G : InternalGrading R M ι) (H : InternalGrading R N κ)
    {f g : M ⊗[R] N →ₗ[R] P}
    (h : ∀ p q, ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, f (x ⊗ₜ y) = g (x ⊗ₜ y)) : f = g :=
  TensorProduct.ext (decompose_lhom_ext₂ G.piece H.piece h)

/-- If `N_q = 0`, then `M_p ⊗ N_q = 0`. -/
theorem bipiece_eq_bot_of_right (G : InternalGrading R M ι) (H : InternalGrading R N κ) (p : ι)
    {q : κ} (hq : H.piece q = ⊥) : G.bipiece H p q = ⊥ := by
  rw [bipiece, hq, Submodule.map₂_bot_right]

/-- The operator on `M` which multiplies the piece of degree `p` by `c p`. -/
noncomputable def scale (G : InternalGrading R M ι) (c : ι → R) : M →ₗ[R] M :=
  homogeneousExtend G.piece fun p => c p • (G.piece p).subtype

/-- `scale c` multiplies an element of degree `p` by `c p`. -/
theorem scale_apply_of_mem (G : InternalGrading R M ι) (c : ι → R) {p : ι} {x : M}
    (hx : x ∈ G.piece p) : G.scale c x = c p • x :=
  homogeneousExtend_of_mem G.piece _ hx

/-- The operators for `c` and `d` compose to the operator for the pointwise product of `c` and
`d`. -/
theorem scale_comp_scale (G : InternalGrading R M ι) (c d : ι → R) :
    G.scale c ∘ₗ G.scale d = G.scale (c * d) :=
  G.linearMap_ext fun p x hx => by
    rw [LinearMap.comp_apply, G.scale_apply_of_mem d hx, map_smul, G.scale_apply_of_mem c hx,
      G.scale_apply_of_mem _ hx, smul_smul, mul_comm, Pi.mul_apply]

/-- The operator for the constant function `1` is the identity. -/
@[simp]
theorem scale_one (G : InternalGrading R M ι) : G.scale 1 = LinearMap.id :=
  G.linearMap_ext fun p x hx => by
    rw [G.scale_apply_of_mem _ hx, Pi.one_apply, one_smul, LinearMap.id_apply]

/-- The operator `scale` for a family of units, as an equivalence. -/
noncomputable def scaleEquiv (G : InternalGrading R M ι) (c : ι → Rˣ) : M ≃ₗ[R] M :=
  .ofLinearMap (G.scale fun p => c p) (G.scale fun p => ↑(c p)⁻¹)
    (by rw [scale_comp_scale, ← G.scale_one]; congr 1; ext p; simp)
    (by rw [scale_comp_scale, ← G.scale_one]; congr 1; ext p; simp)

/-- `scaleEquiv c` multiplies an element of degree `p` by `c p`. -/
theorem scaleEquiv_apply_of_mem (G : InternalGrading R M ι) (c : ι → Rˣ) {p : ι} {x : M}
    (hx : x ∈ G.piece p) : G.scaleEquiv c x = (c p : R) • x :=
  G.scale_apply_of_mem _ hx

/-- The inverse of the operator for `c` is the operator for the pointwise inverse of `c`. -/
@[simp]
theorem scaleEquiv_symm (G : InternalGrading R M ι) (c : ι → Rˣ) :
    (G.scaleEquiv c).symm = G.scaleEquiv c⁻¹ :=
  LinearEquiv.ext fun _ => (rfl)

/-- The operator on `M ⊗ N` which multiplies `M_p ⊗ N_q` by `c p q`. -/
noncomputable def tensorScale (G : InternalGrading R M ι) (H : InternalGrading R N κ)
    (c : ι → κ → R) : M ⊗[R] N →ₗ[R] M ⊗[R] N :=
  TensorProduct.lift (homogeneousExtend G.piece fun p =>
    (TensorProduct.mk R M N).compl₁₂ (G.piece p).subtype (H.scale (c p)))

/-- `tensorScale c` multiplies `x ⊗ y`, for `x ∈ M_p` and `y ∈ N_q`, by `c p q`. -/
theorem tensorScale_tmul (G : InternalGrading R M ι) (H : InternalGrading R N κ) (c : ι → κ → R)
    {p : ι} {q : κ} {x : M} {y : N} (hx : x ∈ G.piece p) (hy : y ∈ H.piece q) :
    G.tensorScale H c (x ⊗ₜ y) = c p q • x ⊗ₜ[R] y := by
  rw [tensorScale, TensorProduct.lift.tmul, homogeneousExtend_of_mem G.piece _ hx,
    LinearMap.compl₁₂_apply, Submodule.subtype_apply, TensorProduct.mk_apply,
    H.scale_apply_of_mem _ hy, TensorProduct.tmul_smul]

/-- The operators for `c` and `d` compose to the operator for the pointwise product of `c` and
`d`. -/
theorem tensorScale_comp_tensorScale (G : InternalGrading R M ι) (H : InternalGrading R N κ)
    (c d : ι → κ → R) :
    G.tensorScale H c ∘ₗ G.tensorScale H d = G.tensorScale H (c * d) :=
  G.tensorProduct_linearMap_ext H fun p q x hx y hy => by
    rw [LinearMap.comp_apply, G.tensorScale_tmul H d hx hy, map_smul, G.tensorScale_tmul H c hx hy,
      G.tensorScale_tmul H _ hx hy, smul_smul, mul_comm, Pi.mul_apply, Pi.mul_apply]

/-- The operator for the constant function `1` is the identity. -/
@[simp]
theorem tensorScale_one (G : InternalGrading R M ι) (H : InternalGrading R N κ) :
    G.tensorScale H 1 = LinearMap.id :=
  G.tensorProduct_linearMap_ext H fun p q x hx y hy => by
    rw [G.tensorScale_tmul H _ hx hy, Pi.one_apply, Pi.one_apply, one_smul, LinearMap.id_apply]

/-- The operator `tensorScale` for a family of units, as an equivalence. -/
noncomputable def tensorScaleEquiv (G : InternalGrading R M ι) (H : InternalGrading R N κ)
    (c : ι → κ → Rˣ) : M ⊗[R] N ≃ₗ[R] M ⊗[R] N :=
  .ofLinearMap (G.tensorScale H fun p q => c p q) (G.tensorScale H fun p q => ↑(c p q)⁻¹)
    (by rw [tensorScale_comp_tensorScale, ← G.tensorScale_one H]; congr 1; ext p q; simp)
    (by rw [tensorScale_comp_tensorScale, ← G.tensorScale_one H]; congr 1; ext p q; simp)

/-- `tensorScaleEquiv c` multiplies `x ⊗ y`, for `x ∈ M_p` and `y ∈ N_q`, by `c p q`. -/
theorem tensorScaleEquiv_tmul (G : InternalGrading R M ι) (H : InternalGrading R N κ)
    (c : ι → κ → Rˣ) {p : ι} {q : κ} {x : M} {y : N} (hx : x ∈ G.piece p) (hy : y ∈ H.piece q) :
    G.tensorScaleEquiv H c (x ⊗ₜ y) = (c p q : R) • x ⊗ₜ[R] y :=
  G.tensorScale_tmul H _ hx hy

/-- The inverse of the operator for `c` is the operator for the pointwise inverse of `c`. -/
@[simp]
theorem tensorScaleEquiv_symm (G : InternalGrading R M ι) (H : InternalGrading R N κ)
    (c : ι → κ → Rˣ) : (G.tensorScaleEquiv H c).symm = G.tensorScaleEquiv H c⁻¹ :=
  LinearEquiv.ext fun _ => (rfl)

end TauCeti.InternalGrading
