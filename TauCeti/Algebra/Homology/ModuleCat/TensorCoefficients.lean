/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Tensoring a complex of modules with a module of coefficients

Let `P` be a complex of modules over a commutative ring `A`, of any shape. For an `A`-module `N`,
the complex `N ⊗_A P` has terms `N ⊗_A Pᵢ`. It is an `A`-linear functor of `N`. If the terms of `P`
are flat, it takes short exact sequences of modules to short exact sequences of complexes. For `P` a
projective resolution of a module `M`, the homology of `N ⊗_A P` is `Tor(N, M)`.

## Main definitions

* `HomologicalComplex.tensorCoefficients P`: the functor `N ↦ N ⊗_A P`.

## Main results

* `HomologicalComplex.shortExact_map_tensorCoefficients`: exactness for `P` with flat terms.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace HomologicalComplex

variable {A : Type u} [CommRing A] {ι : Type*} {c : ComplexShape ι}
  (P : HomologicalComplex (ModuleCat.{u} A) c)

/-- The functor sending an `A`-module `N` to the complex `N ⊗_A P` with terms `N ⊗_A Pᵢ`. -/
@[expose, simps]
def tensorCoefficients : ModuleCat.{u} A ⥤ HomologicalComplex (ModuleCat.{u} A) c where
  obj N := (((tensoringLeft _).obj N).mapHomologicalComplex c).obj P
  map f := (NatTrans.mapHomologicalComplex ((tensoringLeft _).map f) c).app P

instance additive_tensorCoefficients : P.tensorCoefficients.Additive where

instance linear_tensorCoefficients : P.tensorCoefficients.Linear A where

/-- Tensoring a complex of flat modules with a short exact sequence of modules gives a short exact
sequence of complexes. -/
theorem shortExact_map_tensorCoefficients (hP : ∀ i, Module.Flat A (P.X i))
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) :
    (S.map P.tensorCoefficients).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  have := hP i
  exact hS.map_of_exact (tensorRight (P.X i))

end HomologicalComplex
