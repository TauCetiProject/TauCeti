/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# The forgetful functor on modules reflects limits of any size

A cone of `R`-modules whose underlying cone of sets is a limit cone is a limit cone. No bound on
the size of the index category is needed, whereas Mathlib's `ModuleCat.forget_reflectsLimits` only
covers index categories in the universe of the modules. The general statement follows from Mathlib
by factoring the forgetful functor through additive groups. For instance, a presheaf of `R`-modules
on a large site is a sheaf as soon as its underlying presheaf of sets is one.

## Main declarations

* `ModuleCat.reflectsLimitsOfSize_forget`: the forgetful functor from `R`-modules to sets reflects
  limits of any size.
-/

public section

universe w w' v u

open CategoryTheory Limits

namespace ModuleCat

/-- The forgetful functor from modules to sets reflects limits, indexed by categories of any
size. -/
instance reflectsLimitsOfSize_forget {R : Type u} [Ring R] :
    ReflectsLimitsOfSize.{w, w'} (forget (ModuleCat.{v} R)) :=
  inferInstanceAs (ReflectsLimitsOfSize.{w, w'}
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ⋙ forget AddCommGrpCat.{v}))

end ModuleCat
