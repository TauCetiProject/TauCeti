/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic

/-!
# The exterior power functor on modules over a scheme

This file states the exterior powers of sheaves of modules as endofunctors of the category
`X.Modules` of `𝒪_X`-modules on a scheme `X` (`AlgebraicGeometry.Scheme.Modules.exteriorPower`).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The `n`-th exterior power of `𝒪_X`-modules on a scheme `X`, as an endofunctor of `X.Modules`.
It is `SheafOfModules.exteriorPower X.sheaf n`, whose source and target are the category of modules
over `X.sheaf`. That category is `X.Modules` only after unfolding `Scheme.sheaf`, so morphisms
`(SheafOfModules.exteriorPower X.sheaf n).map φ` are not morphisms of `X.Modules` for dot notation
and instance search. This reducible noncomputable abbreviation retypes the functor, and every lemma about
`SheafOfModules.exteriorPower X.sheaf n` applies to it. -/
noncomputable abbrev exteriorPower (n : ℕ) : X.Modules ⥤ X.Modules :=
  SheafOfModules.exteriorPower X.sheaf n

end AlgebraicGeometry.Scheme.Modules
