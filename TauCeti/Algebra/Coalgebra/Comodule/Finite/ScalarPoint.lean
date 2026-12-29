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
commutative `R`-algebra `A`. If `g` acts on `A ⊗[R] V` by a scalar `a`, for a finitely generated
comodule `V`, then it acts on `A ⊗[R] V^⊗n` by `a ^ n`.

If a point acts by a scalar `a` on `V` and by a scalar `b` on `W`, and an `R`-linear functional on
`A` takes the value `1` at `a` and `0` at `b`, then every morphism from `V` to `W` is zero.

## Main declarations

* `TauCeti.FGComoduleCat.endOfPoint_tensorPow_eq_smul_id`: the action on a tensor power.
* `TauCeti.Comodule.Hom.eq_zero_of_endOfPoint_eq_smul_id`: the vanishing of morphisms, for
  comodules over any coalgebra that is an algebra.
* `TauCeti.FGComoduleCat.hom_eq_zero_of_endOfPoint_eq_smul_id`: the same in the category of finitely
  generated comodules.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u v w

namespace Comodule

variable {R H V W A : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Coalgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [AddCommMonoid W] [Module R W] [Comodule R H W]
  [CommSemiring A] [Algebra R A]

/-- **Different scalars force morphisms to vanish.** Suppose that a point acts on `V` by the scalar
`a` and on `W` by the scalar `b`. If a linear functional `φ` has `φ a = 1` and `φ b = 0`, then every
morphism of comodules from `V` to `W` is zero. -/
theorem Hom.eq_zero_of_endOfPoint_eq_smul_id {g : H →ₐ[R] A} {a b : A}
    (hV : endOfPoint V g = a • LinearMap.id) (hW : endOfPoint W g = b • LinearMap.id)
    (φ : A →ₗ[R] R) (ha : φ a = 1) (hb : φ b = 0) (f : Hom R H V W) : f = 0 := by
  ext v
  have h := congrArg (fun t ↦ TensorProduct.lid R W (φ.rTensor W t))
    (f.tmul_apply_eq_tmul_apply hV hW v)
  simpa [ha, hb] using h

end Comodule

namespace FGComoduleCat

section Vanishing

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Algebra R H] [Coalgebra R H]
  {A : Type*} [CommSemiring A] [Algebra R A]

/-- **Different scalars force morphisms to vanish**, in the category of finitely generated
comodules. This is `TauCeti.Comodule.Hom.eq_zero_of_endOfPoint_eq_smul_id`. -/
theorem hom_eq_zero_of_endOfPoint_eq_smul_id {V W : FGComoduleCat.{u, v, w} R H} {g : H →ₐ[R] A}
    {a b : A} (hV : Comodule.endOfPoint V g = a • LinearMap.id)
    (hW : Comodule.endOfPoint W g = b • LinearMap.id) (φ : A →ₗ[R] R) (ha : φ a = 1) (hb : φ b = 0)
    (f : V ⟶ W) : f = 0 :=
  ObjectProperty.hom_ext _ <|
    (Comodule.Hom.eq_zero_of_endOfPoint_eq_smul_id hV hW φ ha hb f.hom).trans hom_zero.symm

end Vanishing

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
