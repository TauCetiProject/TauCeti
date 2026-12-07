/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Line

/-!
# Determinant lines of surjective linear maps

The determinant line `det f = det (ker f) ⊗ (det (coker f))^*` of a surjective linear map `f` is
the determinant line of its kernel (`LinearMap.detLineEquivOfSurjective`): the cokernel is zero,
and the dual of its determinant line is identified with the ring through evaluation at the empty
exterior product. An orientation of a surjective operator, such as the linearized operator along a
regular solution of an elliptic problem, is therefore an orientation of its kernel. This file
records how this identification interacts with the transports of determinant lines.

* `LinearMap.detLineEquivOfSurjective_apply`: the identification is the contraction of the dual
  factor with the exterior product of any family of the right length in the cokernel.
* `LinearMap.detLineEquivOfSurjective_detLineCongrKerCoker`: an isomorphism of determinant lines
  induced by isomorphisms of kernels and cokernels (`LinearMap.detLineCongrKerCoker`) is, read
  through the identifications, the isomorphism of the determinant lines of the kernels.
* `LinearMap.detLineEquivOfSurjective_detLineCongr`: the same for the transport along a commuting
  square (`LinearMap.detLineCongr`), which is the restriction of the square to the kernels; and
  `LinearMap.detLineEquivOfSurjective_detLineCongrOfEq` for the identification of the determinant
  lines of equal maps.

These are the surjective counterparts of `LinearMap.detLineEquivOfBijective_detLineCongrKerCoker`.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {R : Type*} [CommRing R] [Nontrivial R] {M N M' N' : Type*} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N']
  [Module R N'] {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}

/-- **The identification of the determinant line of a surjective map with that of its kernel** is
the contraction of the dual factor with the exterior product of any family `w` of
`dim (coker f) = 0` vectors of the cokernel. -/
theorem detLineEquivOfSurjective_apply (hf : Function.Surjective f)
    (w : Fin (finrank R (N ⧸ range f)) → N ⧸ range f) (y : f.detLine) :
    detLineEquivOfSurjective hf y =
      TensorProduct.rid R _ ((Dual.eval R _ (exteriorPower.ιMulti R _ w)).lTensor _ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul x φ => simp [detLineEquivOfSurjective_tmul_ιMulti hf x φ w]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- **Isomorphisms of kernels and cokernels, for surjective maps.** Read through the
identifications of the determinant lines of the surjective maps `f` and `g` with those of their
kernels, the isomorphism of determinant lines induced by isomorphisms `e₁` of kernels and `e₂` of
cokernels is the isomorphism of the determinant lines of the kernels induced by `e₁`. -/
theorem detLineEquivOfSurjective_detLineCongrKerCoker (hf : Function.Surjective f)
    (hg : Function.Surjective g) (e₁ : ker f ≃ₗ[R] ker g)
    (e₂ : (N ⧸ range f) ≃ₗ[R] (N' ⧸ range g)) (x : f.detLine) :
    detLineEquivOfSurjective hg (detLineCongrKerCoker e₁ e₂ x) =
      e₁.detLineCongr (detLineEquivOfSurjective hf x) := by
  have hcoker := finrank_quotient_range_eq_zero_of_surjective hg
  let w : Fin (finrank R (N' ⧸ range g)) → N' ⧸ range g := fun i ↦ (Fin.cast hcoker i).elim0
  induction x using TensorProduct.inductionOn with
  | tmul a φ =>
    rw [detLineCongrKerCoker_tmul, detLineEquivOfSurjective_tmul_ιMulti hg _ _ w,
      detLineEquivOfSurjective_tmul_ιMulti hf _ _ (e₂.symm ∘ w ∘ Fin.cast e₂.finrank_eq),
      map_smul]
    simp [Function.comp_def]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **Transport along a commuting square, for surjective maps.** Read through the identifications
of the determinant lines of the surjective maps `f` and `g` with those of their kernels, the
transport of determinant lines along a commuting square `g ∘ e₁ = e₂ ∘ f` is the isomorphism of
the determinant lines of the kernels induced by the restriction of `e₁`. -/
theorem detLineEquivOfSurjective_detLineCongr (hf : Function.Surjective f)
    (hg : Function.Surjective g) (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (x : f.detLine) :
    detLineEquivOfSurjective hg (f.detLineCongr e₁ e₂ h x) =
      LinearEquiv.detLineCongr
        (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h))
        (detLineEquivOfSurjective hf x) := by
  rw [detLineCongr_eq_detLineCongrKerCoker, detLineEquivOfSurjective_detLineCongrKerCoker hf hg]

/-- **Equal surjective maps.** Read through the identifications of the determinant lines of the
equal surjective maps `f = g` with those of their kernels, the identification of their
determinant lines is the isomorphism of the determinant lines of their equal kernels. -/
theorem detLineEquivOfSurjective_detLineCongrOfEq {g : M →ₗ[R] N} (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : f = g) (x : f.detLine) :
    detLineEquivOfSurjective hg (detLineCongrOfEq h x) =
      (LinearEquiv.ofEq _ _ (congrArg ker h)).detLineCongr (detLineEquivOfSurjective hf x) := by
  subst h
  rw [detLineCongrOfEq_rfl, LinearEquiv.refl_apply, LinearEquiv.ofEq_rfl,
    LinearEquiv.detLineCongr_refl, LinearEquiv.refl_apply]

/-- The inverse form of `LinearMap.detLineEquivOfSurjective_detLineCongr`: transport along a
commuting square carries the element of `det f` given by `a ∈ det (ker f)` to the element of
`det g` given by the image of `a` under the restriction of `e₁` to the kernels. -/
theorem detLineCongr_detLineEquivOfSurjective_symm (hf : Function.Surjective f)
    (hg : Function.Surjective g) (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (a : TauCeti.detLine R (ker f)) :
    f.detLineCongr e₁ e₂ h ((detLineEquivOfSurjective hf).symm a) =
      (detLineEquivOfSurjective hg).symm (LinearEquiv.detLineCongr
        (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)) a) := by
  rw [LinearEquiv.eq_symm_apply, detLineEquivOfSurjective_detLineCongr hf hg,
    LinearEquiv.apply_symm_apply]

/-- The inverse form of `LinearMap.detLineEquivOfSurjective_detLineCongrOfEq`: the identification
of the determinant lines of equal surjective maps carries the element given by `a ∈ det (ker f)`
to the element given by `a` transported to the equal kernel. -/
theorem detLineCongrOfEq_detLineEquivOfSurjective_symm {g : M →ₗ[R] N}
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f = g)
    (a : TauCeti.detLine R (ker f)) :
    detLineCongrOfEq h ((detLineEquivOfSurjective hf).symm a) =
      (detLineEquivOfSurjective hg).symm
        ((LinearEquiv.ofEq _ _ (congrArg ker h)).detLineCongr a) := by
  rw [LinearEquiv.eq_symm_apply, detLineEquivOfSurjective_detLineCongrOfEq hf hg,
    LinearEquiv.apply_symm_apply]

end LinearMap
