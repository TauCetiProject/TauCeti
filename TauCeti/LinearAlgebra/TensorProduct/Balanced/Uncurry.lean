/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.Basic
public import TauCeti.LinearAlgebra.Dual.Opposite.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# Tensor–Hom adjunction for a balanced tensor product

For a `(D,E)`-bimodule `V`, maps from `V ⊗[E] Z` to a left `D`-module `X` correspond
to `E`-linear maps from `Z` to `Hom_D(V,X)`. The latter carries the left action
`OppositeDual.homModule` by precomposition with the right action on `V`.

The correspondence is linear over the ground ring `k`. The two towers through
`E` ensure that balancing over `E` implies balancing over `k`. Individual
`D`-linear maps need not preserve the ground action.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite OppositeDual

attribute [local instance 100] homModule homModule_smulCommClass leftModule

variable (k E D V Z X : Type*) [CommRing k] [Semiring E] [Semiring D] [SMul k E]
  [AddCommGroup V] [Module k V] [Module D V] [Module Eᵐᵒᵖ V]
  [SMulCommClass D Eᵐᵒᵖ V] [IsScalarTower k Eᵐᵒᵖ V]
  [AddCommGroup Z] [Module k Z] [Module E Z] [IsScalarTower k E Z]
  [AddCommMonoid X] [Module D X]

local notation "T" => BalancedTensorProduct k E V Z

section

variable [SMulCommClass D k V]

private def uncurry (f : Z →ₗ[E] V →ₗ[D] X) : T →ₗ[D] X := by
  let B : V →+ Z →+ X := (LinearMap.toAddMonoidHom'.comp f.toAddMonoidHom).flip
  have h (e : E) (v : V) (z : Z) : B (op e • v) z = B v (e • z) := by
    simp [B]
  refine { toFun := liftAddHom B h, map_add' := map_add _, map_smul' := ?_ }
  intro d t
  rw [RingHom.id_apply]
  induction t using induction_on with
  | ht v z =>
    rw [smul_tmul_left, liftAddHom_tmul, liftAddHom_tmul]
    exact (f z).map_smul d v
  | ha x y hx hy => simp [smul_add, hx, hy]

private theorem uncurry_tmul (f : Z →ₗ[E] V →ₗ[D] X) (v : V) (z : Z) :
    uncurry k E D V Z X f (tmul k E v z) = f z v := by
  unfold uncurry
  exact liftAddHom_tmul ..

private def curry (g : T →ₗ[D] X) : Z →ₗ[E] V →ₗ[D] X where
  toFun z :=
    { toFun := fun v ↦ g (tmul k E v z)
      map_add' := fun v w ↦ by simp [add_tmul]
      map_smul' := fun d v ↦ by
        rw [← smul_tmul_left, map_smul, RingHom.id_apply] }
  map_add' z w := LinearMap.ext fun v ↦ by simp [tmul_add]
  map_smul' e z := LinearMap.ext fun v ↦ by simp [balance]

end

variable [Module k X] [SMulCommClass D k X]

/-- Uncurrying identifies `E`-linear families of `D`-linear maps with `D`-linear
maps out of the balanced tensor product. -/
def uncurryEquiv :
    let _ : SMulCommClass D k V := smulCommClass_of_isScalarTower Eᵐᵒᵖ
    (Z →ₗ[E] V →ₗ[D] X) ≃ₗ[k] (T →ₗ[D] X) := by
  intro hcomm
  exact LinearEquiv.symm
    { toFun := curry k E D V Z X
      invFun := uncurry k E D V Z X
      left_inv _ := LinearMap.toAddMonoidHom_injective
        (addHom_ext fun v z ↦ uncurry_tmul k E D V Z X _ v z)
      right_inv f := LinearMap.ext fun z ↦ LinearMap.ext fun v ↦ uncurry_tmul k E D V Z X f v z
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl }

/-- Uncurrying on a pure tensor evaluates the family at the second factor. -/
@[simp]
theorem uncurryEquiv_tmul (f : Z →ₗ[E] V →ₗ[D] X) (v : V) (z : Z) :
    uncurryEquiv k E D V Z X f (tmul k E v z) = f z v := by
  have : SMulCommClass D k V := smulCommClass_of_isScalarTower Eᵐᵒᵖ
  exact uncurry_tmul k E D V Z X f v z

/-- Currying evaluates the map on a pure tensor. -/
@[simp]
theorem uncurryEquiv_symm_apply
    (g : letI : SMulCommClass D k V := smulCommClass_of_isScalarTower Eᵐᵒᵖ
         T →ₗ[D] X) (z : Z) (v : V) :
    (uncurryEquiv k E D V Z X).symm g z v = g (tmul k E v z) := (rfl)

end TauCeti.BalancedTensorProduct
