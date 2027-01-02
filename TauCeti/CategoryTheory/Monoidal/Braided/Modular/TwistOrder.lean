/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.SMatrix
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Basic
public import TauCeti.CategoryTheory.Semisimple.Basic
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.FiniteOrder
import TauCeti.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Semisimple.CatCenter

/-!
# The order of the twist matrix

Let `C` be a finite semisimple braided pivotal category, linear over an algebraically closed field
`k`, with finitely many simple classes, whose simple objects have finite-dimensional endomorphism
spaces. The matrix `Θ = TauCeti.thetaMatrix k C` is diagonal, with the scalars of the twist `θ` on
the simple classes as entries. Since `θ` is determined by these scalars, `Θ` and `θ` have the same
order. If moreover the tensor product of morphisms is `k`-bilinear and the twist is ribbon, then
this order is finite and positive.

Here `θ` is the twist `TauCeti.balancedOfBraidedPivotal C` of the braided pivotal structure, and its
order is that of the automorphism of the identity functor of `C`.

## Main results

* `TauCeti.thetaMatrix_pow_eq_one_iff`: `Θ ^ n = 1` exactly when `θ ^ n = 1`;
* `TauCeti.orderOf_thetaMatrix`: `Θ` and `θ` have the same order;
* `TauCeti.isOfFinOrder_thetaMatrix`: `Θ` has finite order if the twist is ribbon and the
  tensor product of morphisms is `k`-bilinear.

## References

* S.-H. Ng, P. Schauenburg, *Frobenius–Schur indicators and exponents of spherical categories*,
  Adv. Math. **211** (2007), 34–71, [arXiv:math/0601012](https://arxiv.org/abs/math/0601012), §6
-/

public section

open CategoryTheory MonoidalCategory

universe w v u

namespace TauCeti

variable (k : Type w) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
  [Linear k C] [PivotalCategory C] [BraidedCategory C] [IsFiniteSemisimpleCategory C]

section Order

variable [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)]
  [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]

/-- A power of the twist matrix `Θ` is the identity matrix exactly when the same power of the twist
is the identity. Here `C` is a finite semisimple braided pivotal category, linear over an
algebraically closed field `k`, with finitely many simple classes, whose simple objects have
finite-dimensional endomorphism spaces. -/
theorem thetaMatrix_pow_eq_one_iff (n : ℕ) :
    thetaMatrix k C ^ n = 1 ↔ Aut.of (balancedOfBraidedPivotal C).twist ^ n = 1 := by
  have hc : simpleScalarsToCatCenter k C (fun i ↦ endAlgEquivOfSimple k i.repr
      (End.of ((balancedOfBraidedPivotal C).twist.hom.app i.repr))) =
        End.of (balancedOfBraidedPivotal C).twist.hom := by
    rw [← simpleScalarsToCatCenter_catCenterCharacter (fun i ↦ endAlgEquivOfSimple k i.repr)
      (End.of (balancedOfBraidedPivotal C).twist.hom)]
    refine congrArg _ (funext fun i ↦ ?_)
    rw [AlgEquiv.catCenterCharacter_apply]
    -- By definition `CatCenter.app (End.of τ) X` is the component `τ.app X`.
    exact congrArg _ (End.ext (by rw [CatCenter.appAlgHom_asHom]))
  rw [thetaMatrix_eq_diagonal, Matrix.diagonal_pow, Matrix.diagonal_eq_one,
    ← (simpleScalarsToCatCenter_injective fun i ↦
      (bijective_algebraMap_end_of_simple k i.repr).injective).eq_iff, map_pow, map_one,
    ← Aut.toEnd_injective.eq_iff, map_pow, map_one, hc, Aut.toEnd_of]

/-- The twist matrix `Θ` and the twist have the same order, under the hypotheses of
`TauCeti.thetaMatrix_pow_eq_one_iff`. If the twist has infinite order, both sides are `0`. -/
theorem orderOf_thetaMatrix :
    orderOf (thetaMatrix k C) = orderOf (Aut.of (balancedOfBraidedPivotal C).twist) :=
  orderOf_eq_orderOf_iff.2 (thetaMatrix_pow_eq_one_iff k C)

end Order

/-- The twist matrix `Θ` of a finite semisimple braided pivotal category whose twist is ribbon has
finite order, if the category is linear over an algebraically closed field `k`, with `k`-bilinear
tensor product of morphisms and finitely many simple classes, and the simple objects have
finite-dimensional endomorphism spaces. -/
theorem isOfFinOrder_thetaMatrix [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)] [Fintype (SimpleClasses C)]
    [DecidableEq (SimpleClasses C)]
    (h : letI := balancedOfBraidedPivotal C; RibbonCategory C) :
    IsOfFinOrder (thetaMatrix k C) := by
  let := balancedOfBraidedPivotal C
  have := h
  rw [← orderOf_pos_iff, orderOf_thetaMatrix, orderOf_pos_iff]
  refine RibbonCategory.isOfFinOrder_twist (k := k) fun S _ ↦ ?_
  let e := SimpleClasses.classOfReprIso S
  have : FiniteDimensional k (S ⟶ S) := .equiv (Linear.homCongr k e e)
  exact (bijective_algebraMap_end_of_simple k S).surjective

end TauCeti
