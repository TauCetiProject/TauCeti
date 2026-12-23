/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The tensor product of modules over an algebra is linear over the base

Let `A` be a commutative algebra over a commutative semiring `R`. In the scope `ModuleCat.Algebra`,
Mathlib makes the category of `A`-modules `R`-linear, where `R` acts through `A`. This file proves
that the tensor product over `A` is `R`-linear in both variables. For `R = A` this is the instance
`MonoidalLinear A (ModuleCat A)` of Mathlib.

## Main results

* `ModuleCat.Algebra.instMonoidalLinear`: the category of `A`-modules is monoidal `R`-linear.
-/

public section

open CategoryTheory

universe w u

namespace ModuleCat.Algebra

variable {R : Type u} {A : Type w} [CommSemiring R] [CommRing A] [Algebra R A]

/-- The tensor product over a commutative `R`-algebra `A` is `R`-linear in both variables. -/
scoped instance instMonoidalLinear : MonoidalLinear R (ModuleCat.{w} A) where
  -- By definition, `r : R` acts on morphisms as `algebraMap R A r`.
  whiskerLeft_smul X _ _ r f := MonoidalLinear.whiskerLeft_smul X (algebraMap R A r) f
  smul_whiskerRight r _ _ f Z := MonoidalLinear.smul_whiskerRight (algebraMap R A r) f Z

end ModuleCat.Algebra
