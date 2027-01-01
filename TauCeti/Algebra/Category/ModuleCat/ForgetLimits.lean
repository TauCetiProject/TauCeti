/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# The underlying abelian group of a limit of modules

Let `R` be a `v`-small ring. The functor from `ModuleCat.{v} R` to abelian groups which forgets the
scalar multiplication preserves every limit that exists, of any size. Mathlib's
`ModuleCat.forget₂AddCommGroup_preservesLimitsOfSize` covers limits whose index category is no
larger than the universe of the modules. The general case is needed for sheaves of modules on a
large site, such as the small étale site of a scheme: the underlying presheaf of abelian groups of a
sheaf of `R`-modules is a sheaf
(`CategoryTheory.GrothendieckTopology.HasSheafCompose`).

The proof compares both categories with sets. The forgetful functor from `R`-modules to sets is
corepresentable, so it preserves limits, and the forgetful functor from abelian groups to sets
reflects them.

## Main declarations

* `ModuleCat.preservesLimitsOfSize_forget₂_addCommGrpCat`: the forgetful functor from modules to
  abelian groups preserves limits of any size.
-/

public section

universe w w' v u

open CategoryTheory Limits

namespace ModuleCat

/-- The forgetful functor from modules over a small ring to abelian groups preserves limits of any
size. -/
instance preservesLimitsOfSize_forget₂_addCommGrpCat (R : Type u) [Ring R] [Small.{v} R] :
    PreservesLimitsOfSize.{w', w} (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
  have : PreservesLimitsOfSize.{w', w}
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ⋙ forget AddCommGrpCat.{v}) :=
    inferInstanceAs (PreservesLimitsOfSize.{w', w} (forget (ModuleCat.{v} R)))
  preservesLimits_of_reflects_of_preserves _ (forget AddCommGrpCat.{v})

end ModuleCat
