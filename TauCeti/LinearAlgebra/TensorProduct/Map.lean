/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Evaluating `Hom(M, P) ⊗ Q` at a point

The canonical map `TensorProduct.rTensorHomToHomRTensor : Hom(M, P) ⊗ Q → Hom(M, P ⊗ Q)` sends
`f ⊗ q` to `m ↦ f m ⊗ q`, for semilinear maps `f`. Evaluating its value at `m` is the same as
tensoring the evaluation map `f ↦ f m` with `Q`
(`TensorProduct.rTensorHomToHomRTensor_apply_eq_rTensor`).
A map `F` of Hom spaces that commutes with evaluation, `F f m' = g (f m)`, is turned by
`F ⊗ 1` into `g ⊗ 1` on the values at `m` and `m'`
(`TensorProduct.rTensorHomToHomRTensor_rTensor_apply`). For linear maps, evaluation
`Hom(M, P) ⊗ M → P`, tensored with `Q`, sends `(x ⊗ m)` to the value of `x` at `m`
(`TensorProduct.rTensor_lift_id_rTensor_mk_flip`) and `(f ⊗ y)` to `(f ⊗ 1) y`
(`TensorProduct.rTensor_lift_id_rTensor_mk`). These identities let one compute with
elements of `Hom(M, P) ⊗ Q`, such as the values of a connection on a module of linear maps,
pointwise in `m`.

The file also records that tensoring the map `n ↦ n ⊗ p` on the left with `M` sends `z` to the
reassociation of `z ⊗ p` (`TensorProduct.lTensor_flip_mk`).
-/

public section

open TensorProduct

namespace TensorProduct

variable {R R' S M M' P P' Q : Type*} [CommSemiring R] [CommSemiring R'] [CommSemiring S]
  {σ : R →+* S} {σ' : R' →+* S} [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R' M'] [AddCommMonoid P] [Module S P] [AddCommMonoid P'] [Module S P']
  [AddCommMonoid Q] [Module S Q]

/-- Evaluating `rTensorHomToHomRTensor x` at `m` is tensoring the evaluation at `m` with `Q`. -/
theorem rTensorHomToHomRTensor_apply_eq_rTensor (x : (M →ₛₗ[σ] P) ⊗[S] Q) (m : M) :
    rTensorHomToHomRTensor σ M P Q x m = (LinearMap.id.flip m).rTensor Q x := by
  induction x using TensorProduct.inductionOn with
  | tmul f q => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- If `F : Hom(M, P) → Hom(M', P')` commutes with evaluation, `F f m' = g (f m)`, then
evaluating `(F ⊗ 1) x` at `m'` is `(g ⊗ 1)` of the value of `x` at `m`. -/
theorem rTensorHomToHomRTensor_rTensor_apply {F : (M →ₛₗ[σ] P) →ₗ[S] M' →ₛₗ[σ'] P'}
    {g : P →ₗ[S] P'} {m : M} {m' : M'} (h : ∀ f, F f m' = g (f m))
    (x : (M →ₛₗ[σ] P) ⊗[S] Q) :
    rTensorHomToHomRTensor σ' M' P' Q (F.rTensor Q x) m' =
      g.rTensor Q (rTensorHomToHomRTensor σ M P Q x m) := by
  induction x using TensorProduct.inductionOn with
  | tmul f q => simp [h]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

section Evaluation

variable {R M P Q : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid P]
  [Module R P] [AddCommMonoid Q] [Module R Q]

/-- Evaluation `Hom(M, P) ⊗ M → P`, tensored with `Q`, sends `x ⊗ m`, for `x : Hom(M, P) ⊗ Q`, to
the value of `x` at `m`. -/
@[simp]
theorem rTensor_lift_id_rTensor_mk_flip (x : (M →ₗ[R] P) ⊗[R] Q) (m : M) :
    (lift LinearMap.id).rTensor Q (((mk R (M →ₗ[R] P) M).flip m).rTensor Q x) =
      rTensorHomToHomRTensor (.id R) M P Q x m := by
  have h : lift LinearMap.id ∘ₗ (mk R (M →ₗ[R] P) M).flip m = LinearMap.id.flip m := by
    ext; simp
  rw [← LinearMap.rTensor_comp_apply, h, rTensorHomToHomRTensor_apply_eq_rTensor]

/-- Evaluation `Hom(M, P) ⊗ M → P`, tensored with `Q`, sends `f ⊗ y`, for `y : M ⊗ Q`, to
`(f ⊗ 1) y`. -/
@[simp]
theorem rTensor_lift_id_rTensor_mk (y : M ⊗[R] Q) (f : M →ₗ[R] P) :
    (lift LinearMap.id).rTensor Q ((mk R (M →ₗ[R] P) M f).rTensor Q y) = f.rTensor Q y := by
  have h : lift LinearMap.id ∘ₗ mk R (M →ₗ[R] P) M f = f := by
    ext; simp
  rw [← LinearMap.rTensor_comp_apply, h]

end Evaluation

section Associator

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]

/-- Tensoring the map `n ↦ n ⊗ p` on the left with `M` sends `z : M ⊗ N` to the reassociation of
`z ⊗ p`. -/
theorem lTensor_flip_mk (z : M ⊗[R] N) (p : P) :
    ((mk R N P).flip p).lTensor M z = TensorProduct.assoc R M N P (z ⊗ₜ[R] p) := by
  induction z using TensorProduct.inductionOn with
  | tmul m n => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]

end Associator

end TensorProduct
