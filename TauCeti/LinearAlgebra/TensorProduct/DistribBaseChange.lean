/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Distributing scalar extension over tensor products: coherence

For an `R`-algebra `A`, Mathlib's `TensorProduct.AlgebraTensorModule.distribBaseChange` identifies
`A ⊗[R] (M ⊗[R] N)` with `(A ⊗[R] M) ⊗[A] (A ⊗[R] N)`. Its inverse sends `x ⊗ y`, for
`x ∈ A ⊗[R] M` and `y ∈ A ⊗[R] N`, to their product in `A ⊗[R] (M ⊗[R] N)`; on pure tensors
`(a ⊗ m) ⊗ (b ⊗ n) ↦ a b ⊗ (m ⊗ n)`. This file records that this product is compatible with the
scalar extensions of the associator, the unitors and the symmetry of `R`-modules. So the scalar
extension of an `R`-submodule-valued construction built from these products is associative,
unital and commutative; for instance the tensor product of lattices in scalar extensions.

Naturality of the comparison in each factor is
`TensorProduct.AlgebraTensorModule.distribBaseChange_symm_baseChange_tmul_baseChange`, in
`TauCeti.LinearAlgebra.TensorProduct.Tower`. The symmetry is also stated, for
`distribBaseChange` itself on pure tensors `b ⊗ z`, as
`TensorProduct.AlgebraTensorModule.comm_distribBaseChange` in
`TauCeti.LinearAlgebra.TensorProduct.ScalarExtension`; the forms here are for the inverse on
arbitrary `x ⊗ y`, which is how products of lattices are formed.

For a ring map `f : R →+* S`, Mathlib's `Functor.Monoidal` instance on `ModuleCat.extendScalars f`
(`Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction`) has `distribBaseChange` as its
comparison map, so its coherence contains these identities in bundled form. They are stated here
elementwise, for an arbitrary `R`-algebra `A` and unbundled modules.

## Main definitions

* `TensorProduct.AlgebraTensorModule.tmulBaseChange`: the product
  `A ⊗[R] M × A ⊗[R] N → A ⊗[R] (M ⊗[R] N)`, as an `A`-bilinear map.

## Main results

* `TensorProduct.AlgebraTensorModule.baseChange_assoc_distribBaseChange_symm_tmul`: the product is
  associative along the associator.
* `TensorProduct.AlgebraTensorModule.baseChange_lid_distribBaseChange_symm_one_tmul` and
  `TensorProduct.AlgebraTensorModule.baseChange_rid_distribBaseChange_symm_tmul_one`: `1 ⊗ 1` is a
  unit along the unitors.
* `TensorProduct.AlgebraTensorModule.baseChange_comm_distribBaseChange_symm_tmul`: the product is
  commutative along the symmetry.
-/

public section

open TensorProduct

namespace TensorProduct.AlgebraTensorModule

variable {R A M N P : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

variable (R A M N) in
/-- The `A`-bilinear product `A ⊗[R] M × A ⊗[R] N → A ⊗[R] (M ⊗[R] N)`, sending `x` and `y` to the
inverse of `distribBaseChange` at `x ⊗ y`; on pure tensors `a ⊗ m` and `b ⊗ n` it is
`a b ⊗ (m ⊗ n)`. It is `TensorProduct.curry` of that inverse. -/
@[expose] noncomputable def tmulBaseChange : A ⊗[R] M →ₗ[A] A ⊗[R] N →ₗ[A] A ⊗[R] (M ⊗[R] N) :=
  TensorProduct.curry (distribBaseChange R A M N).symm.toLinearMap

@[simp]
theorem tmulBaseChange_apply (x : A ⊗[R] M) (y : A ⊗[R] N) :
    tmulBaseChange R A M N x y = (distribBaseChange R A M N).symm (x ⊗ₜ[A] y) := (rfl)

/-- The product `A ⊗[R] M × A ⊗[R] N → A ⊗[R] (M ⊗[R] N)` given by the inverse of
`distribBaseChange` is associative along the scalar extension of the associator. -/
theorem baseChange_assoc_distribBaseChange_symm_tmul (x : A ⊗[R] M) (y : A ⊗[R] N)
    (z : A ⊗[R] P) :
    (TensorProduct.assoc R M N P).toLinearMap.baseChange A
        ((distribBaseChange R A (M ⊗[R] N) P).symm
          ((distribBaseChange R A M N).symm (x ⊗ₜ[A] y) ⊗ₜ[A] z)) =
      (distribBaseChange R A M (N ⊗[R] P)).symm
        (x ⊗ₜ[A] (distribBaseChange R A N P).symm (y ⊗ₜ[A] z)) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [tmul_add, add_tmul, map_add, h₁, h₂]
    | tmul b n =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
      | tmul d p => simp [mul_assoc]

/-- `1 ⊗ 1` is a left unit for the product given by the inverse of `distribBaseChange`, along
the scalar extension of the left unitor. -/
theorem baseChange_lid_distribBaseChange_symm_one_tmul (x : A ⊗[R] M) :
    (TensorProduct.lid R M).toLinearMap.baseChange A
        ((distribBaseChange R A R M).symm (((1 : A) ⊗ₜ[R] (1 : R)) ⊗ₜ[A] x)) = x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
  | tmul a m => simp

/-- `1 ⊗ 1` is a right unit for the product given by the inverse of `distribBaseChange`, along
the scalar extension of the right unitor. -/
theorem baseChange_rid_distribBaseChange_symm_tmul_one (x : A ⊗[R] M) :
    (TensorProduct.rid R M).toLinearMap.baseChange A
        ((distribBaseChange R A M R).symm (x ⊗ₜ[A] ((1 : A) ⊗ₜ[R] (1 : R)))) = x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul a m => simp

/-- The product given by the inverse of `distribBaseChange` is commutative along the scalar
extension of the symmetry `M ⊗ N ≃ N ⊗ M`. -/
theorem baseChange_comm_distribBaseChange_symm_tmul (x : A ⊗[R] M) (y : A ⊗[R] N) :
    (TensorProduct.comm R M N).toLinearMap.baseChange A
        ((distribBaseChange R A M N).symm (x ⊗ₜ[A] y)) =
      (distribBaseChange R A N M).symm (y ⊗ₜ[A] x) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_tmul, tmul_add, map_add, h₁, h₂]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [tmul_add, add_tmul, map_add, h₁, h₂]
    | tmul b n => simp [mul_comm]

end TensorProduct.AlgebraTensorModule
