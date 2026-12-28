/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The skyscraper of a vector space at the generic point

On an irreducible scheme, a vector space over the generic stalk gives a sheaf of
rational vectors, with the same space of sections on every nonempty open.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IrreducibleSpace X] (V : Type u)
  [AddCommGroup V] [Module X.functionField V]

/-- The sheaf of rational vectors. -/
noncomputable abbrev genericSkyscraper : X.Modules :=
  @TauCeti.SheafOfModules.skyscraper _ X.sheaf (genericPoint X) V _
    (inferInstanceAs (Module X.functionField V))

end TauCeti.AlgebraicGeometry
