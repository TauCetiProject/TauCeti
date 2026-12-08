/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Basic instances for smooth morphisms

Instance search does not derive `CategoryTheory.MorphismProperty.RespectsIso` for Mathlib's
`AlgebraicGeometry.Smooth` from its stability under base change, so it is registered here, as
`TauCeti.AlgebraicGeometry.etale_respectsIso` is for étale morphisms.

## Main declarations

* `TauCeti.smooth_respectsIso`: being smooth is invariant under isomorphisms
  of source and target.
-/

public section

namespace TauCeti

/-- Being smooth is invariant under isomorphisms of source and target. -/
instance smooth_respectsIso :
    CategoryTheory.MorphismProperty.RespectsIso @AlgebraicGeometry.Smooth :=
  CategoryTheory.MorphismProperty.IsStableUnderBaseChange.respectsIso

end TauCeti
