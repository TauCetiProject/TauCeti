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
# Points which act by scalars on tensor powers

Let `H` be a bialgebra over a commutative semiring `R` and `g : H →ₐ[R] A` a point with values in a
commutative `R`-algebra `A`. If `g` acts on `A ⊗[R] V` by a scalar `a`, for a finitely generated
comodule `V`, then it acts on `A ⊗[R] V^⊗n` by `a ^ n`.

## Main declarations

* `TauCeti.FGComoduleCat.endOfPoint_tensorPow_eq_smul_id`: the action on a tensor power.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u v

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
