/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Tower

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


section BaseChange

variable {A B Ω Ω' M N : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid Ω] [Module A Ω] [AddCommMonoid Ω'] [Module B Ω']
  [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]

/-- Applying `f.baseChange B ⊗ id` after distributing `1 ⊗ t` and mapping the second factor by `φ`
agrees with applying `f ⊗ id` before distributing and mapping by `φ`. -/
theorem baseChange_rTensor_lTensor_distribBaseChange (φ : B ⊗[A] Ω →ₗ[B] Ω') (f : M →ₗ[A] N)
    (t : M ⊗[A] Ω) :
    (f.baseChange B).rTensor Ω'
        (φ.lTensor (B ⊗[A] M) (AlgebraTensorModule.distribBaseChange A B M Ω (1 ⊗ₜ t))) =
      φ.lTensor (B ⊗[A] N)
        (AlgebraTensorModule.distribBaseChange A B N Ω (1 ⊗ₜ f.rTensor Ω t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul m ω => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

/-- Evaluation at `1 ⊗ m` commutes with base change of Hom-valued one-forms. -/
theorem rTensorHomToHomRTensor_baseChangeHom (φ : B ⊗[A] Ω →ₗ[B] Ω') (t : (M →ₗ[A] N) ⊗[A] Ω)
    (m : M) :
    rTensorHomToHomRTensor (.id B) (B ⊗[A] M) (B ⊗[A] N) Ω'
        (((LinearMap.baseChangeHom A B M N).liftBaseChange B).rTensor Ω'
          (φ.lTensor _ (AlgebraTensorModule.distribBaseChange A B (M →ₗ[A] N) Ω (1 ⊗ₜ t))))
        (1 ⊗ₜ m) =
      φ.lTensor _ (AlgebraTensorModule.distribBaseChange A B N Ω
        (1 ⊗ₜ rTensorHomToHomRTensor (.id A) M N Ω t m)) := by
  rw [rTensorHomToHomRTensor_apply_eq_rTensor, ← LinearMap.rTensor_comp_apply]
  have hcomp :
      (LinearMap.id (R := B) (M := B ⊗[A] M →ₗ[B] B ⊗[A] N)).flip (1 ⊗ₜ[A] m) ∘ₗ
        (LinearMap.baseChangeHom A B M N).liftBaseChange B =
      ((LinearMap.id (R := A) (M := M →ₗ[A] N)).flip m).baseChange B := by
    ext f
    simp
  rw [hcomp, baseChange_rTensor_lTensor_distribBaseChange, rTensorHomToHomRTensor_apply_eq_rTensor]

end BaseChange

end TensorProduct
