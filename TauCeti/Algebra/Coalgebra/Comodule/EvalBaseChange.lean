/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.LinearAlgebra.TensorProduct.EvalBaseChange

/-!
# Evaluation of a coaction in a scalar extension

Let `N` be a right comodule over an `R`-coalgebra `C`, with an action of an `R`-algebra `A`, and let
`T` be an `A`-algebra. A linear map `l : C → T` gives the map `N → T ⊗[A] N`, `n ↦ ∑ l (n₁) ⊗ n₀`,
which is `TensorProduct.evalBaseChange` after the coaction. This file proves that the counit
gives the map `n ↦ 1 ⊗ n`. No compatibility between the coaction and the action of `A` is necessary.
It also computes the evaluation at a convolution product of points of a bialgebra, and proves that
the evaluation at an algebra morphism respects tensor products over `A`.

For `A = R` and a point `g` of a bialgebra, the evaluation is `TauCeti.Comodule.pointCochain`.

## Main results

* `TauCeti.Comodule.evalBaseChange_counit_coact`: the statement for the counit of a coalgebra.
* `TauCeti.Comodule.evalBaseChange_one_coact`: the statement for the unit of the monoid of points of
  a bialgebra.
* `TauCeti.Comodule.evalBaseChange_convMul`: the evaluation at a convolution product of points.
* `AlgHom.distribBaseChange_evalBaseChange_tensorCombine`: the evaluation of the product
  `(m ⊗ n) ⊗ h h'` is the tensor product of the evaluations of `m ⊗ h` and `n ⊗ h'`.
-/

public section

open scoped TensorProduct
open WithConv
open _root_.TensorProduct (evalBaseChange evalBaseChange_tmul evalBaseChange_comp)

namespace TauCeti.Comodule

variable {R A T N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Evaluation of the coaction at the counit: `∑ ε (n₁) ⊗ n₀ = 1 ⊗ n`. -/
@[simp]
theorem evalBaseChange_counit_coact {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [Comodule R C N] [Semiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] (n : N) :
    evalBaseChange A N (Algebra.linearMap R T ∘ₗ Coalgebra.counit)
      (coact (R := R) (C := C) n) = 1 ⊗ₜ n := by
  rw [evalBaseChange_comp, lTensor_counit_coact]
  simp

/-- The unit of the monoid of points acts as the identity: `∑ ε (n₁) ⊗ n₀ = 1 ⊗ n`. -/
@[simp]
theorem evalBaseChange_one_coact {H : Type*} [Semiring H] [Bialgebra R H] [Comodule R H N]
    [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] (n : N) :
    evalBaseChange A N (1 : WithConv (H →ₐ[R] T)).ofConv.toLinearMap (coact (R := R) (C := H) n) =
      1 ⊗ₜ n := by
  have h : (1 : WithConv (H →ₐ[R] T)).ofConv.toLinearMap =
      Algebra.linearMap R T ∘ₗ Coalgebra.counit :=
    LinearMap.ext AlgHom.convOne_apply
  rw [h, evalBaseChange_counit_coact]

/-- The evaluation of `w` at a convolution product `g * h` of points is the evaluation of
`(id ⊗ Δ) w` at the pair `(g, h)`, a point of `H ⊗[R] H`. -/
theorem evalBaseChange_convMul {H : Type*} [Semiring H] [Bialgebra R H]
    [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
    (g h : WithConv (H →ₐ[R] T)) (w : N ⊗[R] H) :
    evalBaseChange A N (g * h).ofConv.toLinearMap w =
      evalBaseChange A N
        (Algebra.TensorProduct.lift g.ofConv h.ofConv fun _ _ ↦ .all _ _).toLinearMap
        ((Coalgebra.comul (R := R) (A := H)).lTensor N w) := by
  have hgh : (g * h).ofConv.toLinearMap =
      (Algebra.TensorProduct.lift g.ofConv h.ofConv fun _ _ ↦ .all _ _).toLinearMap ∘ₗ
        Coalgebra.comul :=
    LinearMap.ext (AlgHom.convMul_apply g h)
  rw [hgh, evalBaseChange_comp]

/-- **The evaluation at an algebra morphism respects tensor products.** Under the isomorphism
`T ⊗[A] (M ⊗[A] N) ≃ (T ⊗[A] M) ⊗[T] (T ⊗[A] N)`, the value `g (h h') ⊗ (m ⊗ n)` at the product of
`m ⊗ h` and `n ⊗ h'` is the tensor product of the values `g (h) ⊗ m` and `g (h') ⊗ n`. -/
theorem _root_.AlgHom.distribBaseChange_evalBaseChange_tensorCombine
    {H M : Type*} [Semiring H] [Algebra R H]
    [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    (g : H →ₐ[R] T) (y : M ⊗[R] H) (z : N ⊗[R] H) :
    TensorProduct.AlgebraTensorModule.distribBaseChange A T M N
        (evalBaseChange A (M ⊗[A] N) g.toLinearMap
          ((TensorProduct.mapOfCompatibleSMul A R R M N).rTensor H (tensorCombine (y ⊗ₜ z)))) =
      evalBaseChange A M g.toLinearMap y ⊗ₜ evalBaseChange A N g.toLinearMap z := by
  rw [← LinearEquiv.eq_symm_apply]
  induction y with
  | add y y' hy hy' => simp only [TensorProduct.add_tmul, map_add, hy, hy']
  | tmul m h =>
    induction z with
    | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
    | tmul n h' => simp

end TauCeti.Comodule
