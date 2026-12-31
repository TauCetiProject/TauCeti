/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.CategoryTheory.Sites.Units.Basic

/-!
# Regular units and the additive structure sheaf

The sheaf of regular units `𝒪_X^×` applies the units functor to the structure sheaf.
Its group operation is written additively for sheaf cohomology.
The additive structure sheaf is the underlying additive sheaf of the unit module.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

/-- The sheaf `𝒪_X^×` of regular units, regarded as a sheaf of additive commutative groups. -/
noncomputable abbrev regularUnitSheaf (X : Scheme.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf

/-- The additive abelian sheaf underlying the structure sheaf `𝒪_X`. -/
noncomputable abbrev additiveStructureSheaf (X : Scheme.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj (SheafOfModules.unit X.ringCatSheaf)

end AlgebraicGeometry.Scheme
