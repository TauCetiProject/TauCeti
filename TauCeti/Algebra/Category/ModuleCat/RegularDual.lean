/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The regular dual of modules

For a ring `A`, the regular dual `Hom_A(-, A)` sends a left `A`-module `M` to the right
`A`-module `Module.Dual A M`, on which `A` acts through its action on the target `A`. It is a
contravariant additive functor, written here as `ModuleCat.regularDual`, a functor from left
`A`-modules to the opposite of the category of right `A`-modules. A map acts by precomposition.

## Main definitions

* `ModuleCat.regularDual`: the regular dual `Hom_A(-, A)`.
-/

public section

open CategoryTheory Opposite

universe v z

namespace ModuleCat

/-- The regular dual `Hom_A(-, A)`, from left `A`-modules to the opposite of right
`A`-modules. A map acts by precomposition. -/
@[expose, simps]
def regularDual (A : Type v) [Ring A] : ModuleCat.{z} A ⥤ (ModuleCat.{max z v} Aᵐᵒᵖ)ᵒᵖ where
  obj M := op (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M))
  map g := (ModuleCat.ofHom (g.hom.lcomp Aᵐᵒᵖ A)).op

instance (A : Type v) [Ring A] : (regularDual.{v, z} A).Additive where

end ModuleCat
