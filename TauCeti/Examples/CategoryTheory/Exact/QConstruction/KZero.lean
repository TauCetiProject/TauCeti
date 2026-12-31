/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.Opposite
import TauCeti.CategoryTheory.Exact.QConstruction.KZero
import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace

/-!
# Example: `K₀` of finite-dimensional vector spaces

For the abelian category of finite-dimensional vector spaces over a division ring `k`, the
fundamental group of the classifying space of the Q-construction is infinite cyclic. The isomorphism
with `ℤ` sends the loop class of a vector space to its dimension.

`K₀` of the opposite exact category is infinite cyclic too, by opposite duality, and the loop class
of the opposite of the one-dimensional space `k` corresponds to `1`.
-/

open CategoryTheory

universe v u

namespace TauCeti.ExactStructure

variable (k : Type u) [DivisionRing k] [Small.{v} k]

noncomputable example :
    (ExactStructure.abelian (FGModuleCat.{v} k)).KGroup 0 ≃* Multiplicative ℤ :=
  (exactK0MulEquivKGroup _).symm.trans
    (AddEquiv.toMultiplicative
      ((AbelianK0.toExactK0 (FGModuleCat.{v} k)).symm.trans (AbelianK0.finrankEquiv k)))

example (V : FGModuleCat.{v} k) :
    AbelianK0.finrankEquiv k ((AbelianK0.toExactK0 (FGModuleCat.{v} k)).symm
      ((exactK0MulEquivKGroup _).symm (loopClass _ V)).toAdd) = Module.finrank k V := by
  simp

noncomputable example :
    (ExactStructure.abelian (FGModuleCat.{v} k)).op.KGroup 0 ≃* Multiplicative ℤ :=
  (KGroup.opEquiv _ 0).symm.trans ((exactK0MulEquivKGroup _).symm.trans
    (AddEquiv.toMultiplicative
      ((AbelianK0.toExactK0 (FGModuleCat.{v} k)).symm.trans (AbelianK0.finrankEquiv k))))

example : AbelianK0.finrankEquiv.{u, u} k ((AbelianK0.toExactK0 (FGModuleCat.{u} k)).symm
    ((exactK0MulEquivKGroup _).symm ((KGroup.opEquiv _ 0).symm
      (loopClass _ (Opposite.op (FGModuleCat.of k k))))).toAdd) = 1 := by
  simp

end TauCeti.ExactStructure
