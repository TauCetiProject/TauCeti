/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Points which act by scalars

Let `H` be a bialgebra over a commutative semiring `R` and `g : H →ₐ[R] A` a point with values in a
commutative `R`-algebra `A`. Suppose that `g` acts on `A ⊗[R] V` by a scalar `a` and on `A ⊗[R] W`
by a scalar `b`. Then it acts on `A ⊗[R] (V ⊗[R] W)` by `a * b`, and every morphism `f : V → W` of
comodules satisfies `a ⊗ f v = b ⊗ f v` in `A ⊗[R] W`.

The coaction of `V` itself need not be given by a group-like element of `H`, as in
`TauCeti.Comodule.endOfPoint_groupLike`: a scalar matrix acts by a scalar on the standard
representation of `SLₙ`.

## Main declarations

* `TauCeti.Comodule.endOfPoint_tensor_eq_smul_id`: the action on a tensor product.
* `TauCeti.FGComoduleCat.endOfPoint_tensorPow_eq_smul_id`: the action on a tensor power.
* `TauCeti.Comodule.Hom.tmul_apply_eq_tmul_apply`: a morphism between two comodules on which a
  point acts by scalars.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti

universe u v

namespace Comodule

variable {R H A V W : Type*} [CommSemiring R] [Semiring H] [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Suppose that a point acts on `V` by the scalar `a` and on `W` by the scalar `b`. Then every
morphism of comodules `f : V → W` satisfies `a ⊗ f v = b ⊗ f v`. -/
theorem Hom.tmul_apply_eq_tmul_apply [Algebra R H] [Coalgebra R H] [Comodule R H V]
    [Comodule R H W] (f : Hom R H V W) {g : H →ₐ[R] A} {a b : A}
    (hV : endOfPoint V g = a • LinearMap.id) (hW : endOfPoint W g = b • LinearMap.id) (v : V) :
    a ⊗ₜ[R] f v = b ⊗ₜ[R] f v := by
  have h := LinearMap.congr_fun (baseChange_comp_endOfPoint f g) (1 ⊗ₜ[R] v)
  simpa [hV, hW, TensorProduct.smul_tmul'] using h

attribute [local instance] tensor

/-- If a point acts on `V` by the scalar `a` and on `W` by the scalar `b`, then it acts on `V ⊗ W`
by the scalar `a * b`. -/
theorem endOfPoint_tensor_eq_smul_id [Bialgebra R H] [Comodule R H V] [Comodule R H W]
    {g : H →ₐ[R] A} {a b : A} (hV : endOfPoint V g = a • LinearMap.id)
    (hW : endOfPoint W g = b • LinearMap.id) :
    endOfPoint (V ⊗[R] W) g = (a * b) • LinearMap.id := by
  have h := endOfPoint_tensor (V := V) (W := W) g
  rw [hV, hW, TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_id,
    smul_smul, LinearMap.comp_smul, LinearMap.comp_id] at h
  refine (LinearMap.cancel_right (LinearEquiv.surjective
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm)).mp ?_
  rw [LinearMap.smul_comp, LinearMap.id_comp]
  exact h.symm

end Comodule

namespace FGComoduleCat

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  {A : Type*} [CommSemiring A] [Algebra R A]

/-- If a point acts on `V` by the scalar `a`, then it acts on the tensor power `V^⊗n` by the scalar
`a ^ n`. -/
theorem endOfPoint_tensorPow_eq_smul_id (V : FGComoduleCat.{u, v, u} R H) {g : H →ₐ[R] A} {a : A}
    (hV : Comodule.endOfPoint V g = a • LinearMap.id) (n : ℕ) :
    Comodule.endOfPoint (tensorPow V n : FGComoduleCat.{u, v, u} R H) g =
      a ^ n • LinearMap.id := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    -- The unit object is the trivial comodule on `R`.
    exact Comodule.endOfPoint_trivial (V := R) g
  | succ n ih =>
    rw [pow_succ']
    -- The tensor product of two objects is the tensor product of comodules.
    exact Comodule.endOfPoint_tensor_eq_smul_id hV ih

end FGComoduleCat

end TauCeti
