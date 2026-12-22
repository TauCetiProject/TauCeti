/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Flat values of module coefficient functors over `ℚ`-algebras

For a commutative ring `k` that is a `ℚ`-algebra, every `k`-module is a `ℚ`-vector space, so
it has unique division and is flat over `ℤ`. Hence the abelian-group-valued functor
`Functor.moduleCoeff F` underlying a functor `F : C ⥤ ModuleCat k` has flat values.

## Main results

* `CategoryTheory.Functor.hasFlatValues_moduleCoeff`: for a `ℚ`-algebra `k` and
  `F : C ⥤ ModuleCat k`, the functor `moduleCoeff F` has flat values.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/Cohomology/Hodge/Site.lean`
  (the `HasFlatValues (moduleCoeff F)` instance for a field `k` of characteristic zero); Apache
  2.0, Copyright 2026 Anthropic, PBC. Generalized here from fields of characteristic zero to
  `ℚ`-algebras, which covers them through `DivisionRing.toRatAlgebra`.
-/

public section

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {k : Type*} [CommRing k] [Algebra ℚ k]

/-- Over a `ℚ`-algebra `k`, the values of a functor `F : C ⥤ ModuleCat k` are `ℚ`-vector spaces
(through `algebraMap ℚ k`), so they have unique division and are flat over `ℤ`. -/
instance hasFlatValues_moduleCoeff (F : C ⥤ ModuleCat.{w} k) : (moduleCoeff F).HasFlatValues :=
  ⟨fun c ↦
    letI : Module ℚ (F.obj c) := Module.compHom (F.obj c) (algebraMap ℚ k)
    haveI : HasUniqueDiv (F.obj c) := HasUniqueDiv.of_module_rat (F.obj c)
    inferInstanceAs (Module.Flat ℤ (F.obj c))⟩

end CategoryTheory.Functor
