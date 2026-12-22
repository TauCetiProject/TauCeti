/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# Diagonal operators on tensor products of graded modules

Let `M` and `N` be modules graded by `ι`, and let `c : ι → ι → R`. The operator
`InternalGrading.tensorScale` on `M ⊗ N` multiplies `M_p ⊗ N_q` by `c p q`. When the values of `c`
are units it is invertible (`InternalGrading.tensorScaleEquiv`). For a bicharacter `c` of the weight
lattice of a quantum group it is the diagonal part of the braiding of weight modules.

## Main definitions

* `TauCeti.InternalGrading.bipiece`: the submodule `M_p ⊗ N_q` of `M ⊗ N`.
* `TauCeti.InternalGrading.scale`: the operator on `M` which multiplies `M_p` by `c p`.
* `TauCeti.InternalGrading.tensorScale`, `TauCeti.InternalGrading.tensorScaleEquiv`: the operator on
  `M ⊗ N` which multiplies `M_p ⊗ N_q` by `c p q`.

## Main results

* `TauCeti.InternalGrading.tensorProduct_linearMap_ext`: linear maps on `M ⊗ N` agree if they agree
  on tensors of homogeneous elements.
* `TauCeti.InternalGrading.tensorScale_comp_tensorScale`: the operators for `c` and `d` compose to
  the operator for the pointwise product.
-/

public section

open DirectSum TensorProduct

namespace TauCeti.InternalGrading

variable {R M N P ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] [DecidableEq ι]

/-- Linear maps on a tensor product of graded modules agree if they agree on tensors of homogeneous
elements. -/
theorem tensorProduct_linearMap_ext (G : InternalGrading R M ι) (H : InternalGrading R N ι)
    {f g : M ⊗[R] N →ₗ[R] P}
    (h : ∀ p q, ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, f (x ⊗ₜ y) = g (x ⊗ₜ y)) : f = g :=
  TensorProduct.ext (G.linearMap_ext fun p x hx => H.linearMap_ext fun q y hy => h p q x hx y hy)

/-- The submodule `M_p ⊗ N_q` of `M ⊗ N`. -/
abbrev bipiece (G : InternalGrading R M ι) (H : InternalGrading R N ι) (p q : ι) :
    Submodule R (M ⊗[R] N) :=
  Submodule.map₂ (TensorProduct.mk R M N) (G.piece p) (H.piece q)

/-- If `N_q = 0`, then `M_p ⊗ N_q = 0`. -/
theorem bipiece_eq_bot_of_right (G : InternalGrading R M ι) (H : InternalGrading R N ι) (p : ι)
    {q : ι} (hq : H.piece q = ⊥) : G.bipiece H p q = ⊥ := by
  rw [bipiece, hq, Submodule.map₂_bot_right]

/-- The operator on `M` which multiplies the piece of degree `p` by `c p`. -/
noncomputable def scale (G : InternalGrading R M ι) (c : ι → R) : M →ₗ[R] M :=
  DirectSum.toModule R ι M (fun p => c p • (G.piece p).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv G.piece).toLinearMap

/-- `scale c` multiplies an element of degree `p` by `c p`. -/
theorem scale_apply_of_mem (G : InternalGrading R M ι) (c : ι → R) {p : ι} {x : M}
    (hx : x ∈ G.piece p) : G.scale c x = c p • x := by
  have := DirectSum.decomposeLinearEquiv_apply_coe (R := R) G.piece p ⟨x, hx⟩
  simp only [scale, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, this, DirectSum.toModule_lof,
    LinearMap.smul_apply, Submodule.subtype_apply]

/-- The operator on `M ⊗ N` which multiplies `M_p ⊗ N_q` by `c p q`. -/
noncomputable def tensorScale (G : InternalGrading R M ι) (H : InternalGrading R N ι)
    (c : ι → ι → R) : M ⊗[R] N →ₗ[R] M ⊗[R] N :=
  TensorProduct.lift (DirectSum.toModule R ι (N →ₗ[R] M ⊗[R] N)
    (fun p => (TensorProduct.mk R M N).compl₁₂ (G.piece p).subtype (H.scale (c p))) ∘ₗ
      (DirectSum.decomposeLinearEquiv G.piece).toLinearMap)

/-- `tensorScale c` multiplies `x ⊗ y`, for `x ∈ M_p` and `y ∈ N_q`, by `c p q`. -/
theorem tensorScale_tmul (G : InternalGrading R M ι) (H : InternalGrading R N ι) (c : ι → ι → R)
    {p q : ι} {x : M} {y : N} (hx : x ∈ G.piece p) (hy : y ∈ H.piece q) :
    G.tensorScale H c (x ⊗ₜ y) = c p q • x ⊗ₜ[R] y := by
  have := DirectSum.decomposeLinearEquiv_apply_coe (R := R) G.piece p ⟨x, hx⟩
  simp only [tensorScale, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, this,
    DirectSum.toModule_lof, LinearMap.compl₁₂_apply, Submodule.subtype_apply,
    TensorProduct.mk_apply, H.scale_apply_of_mem _ hy, TensorProduct.tmul_smul]

/-- The operators for `c` and `d` compose to the operator for the pointwise product of `c` and
`d`. -/
theorem tensorScale_comp_tensorScale (G : InternalGrading R M ι) (H : InternalGrading R N ι)
    (c d : ι → ι → R) :
    G.tensorScale H c ∘ₗ G.tensorScale H d = G.tensorScale H fun p q => c p q * d p q :=
  G.tensorProduct_linearMap_ext H fun p q x hx y hy => by
    rw [LinearMap.comp_apply, G.tensorScale_tmul H d hx hy, map_smul, G.tensorScale_tmul H c hx hy,
      G.tensorScale_tmul H _ hx hy, smul_smul, mul_comm]

/-- The operator for the constant function `1` is the identity. -/
@[simp]
theorem tensorScale_one (G : InternalGrading R M ι) (H : InternalGrading R N ι) :
    G.tensorScale H (fun _ _ => 1) = LinearMap.id :=
  G.tensorProduct_linearMap_ext H fun p q x hx y hy => by
    rw [G.tensorScale_tmul H _ hx hy, one_smul, LinearMap.id_apply]

/-- The operator `tensorScale` for a family of units, as an equivalence. -/
noncomputable def tensorScaleEquiv (G : InternalGrading R M ι) (H : InternalGrading R N ι)
    (c : ι → ι → Rˣ) : M ⊗[R] N ≃ₗ[R] M ⊗[R] N :=
  .ofLinearMap (G.tensorScale H fun p q => c p q) (G.tensorScale H fun p q => ↑(c p q)⁻¹)
    (by simp only [tensorScale_comp_tensorScale, Units.mul_inv, tensorScale_one])
    (by simp only [tensorScale_comp_tensorScale, Units.inv_mul, tensorScale_one])

/-- `tensorScaleEquiv c` multiplies `x ⊗ y`, for `x ∈ M_p` and `y ∈ N_q`, by `c p q`. -/
theorem tensorScaleEquiv_tmul (G : InternalGrading R M ι) (H : InternalGrading R N ι)
    (c : ι → ι → Rˣ) {p q : ι} {x : M} {y : N} (hx : x ∈ G.piece p) (hy : y ∈ H.piece q) :
    G.tensorScaleEquiv H c (x ⊗ₜ y) = (c p q : R) • x ⊗ₜ[R] y :=
  G.tensorScale_tmul H _ hx hy

end TauCeti.InternalGrading
