/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.CategoryTheory.Preadditive.Projective.Replete

/-!
# Repleteness of module categories, two ways

`ModuleCat.{v} R` is replete in every universe (`TauCeti.isReplete_moduleCat`, through the
forgetful functor to types). When `R` is `v`-small, `ModuleCat.{v} R` has enough projectives, and
`TauCeti.IsReplete.of_enoughProjectives` gives repleteness again. In both cases countable products
of modules are exact, by `TauCeti.IsReplete.countableAB4Star`.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace RepleteExamples

universe v u

/-- Repleteness of `ModuleCat.{v} R` from enough projectives, for `v`-small `R`. -/
example (R : Type u) [Ring R] [Small.{v} R] : IsReplete (ModuleCat.{v} R) :=
  IsReplete.of_enoughProjectives

/-- Countable products of modules are exact, in every universe, by repleteness. -/
example (R : Type u) [Ring R] : CountableAB4Star (ModuleCat.{v} R) :=
  IsReplete.countableAB4Star

end RepleteExamples

end TauCeti
