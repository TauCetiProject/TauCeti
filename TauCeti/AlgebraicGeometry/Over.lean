/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Properties of schemes viewed over a base

The bundled object `X.asOver S` retains local finite type of the structure morphism and
compactness of the underlying scheme. The instances below transfer these properties from
the unbundled scheme and its structure morphism.
-/

public section

namespace AlgebraicGeometry.Scheme

universe u

variable (X S : Scheme.{u}) [X.Over S]

/-- Viewing a scheme over its base preserves local finite type of its structure morphism. -/
instance locallyOfFiniteType_asOver [LocallyOfFiniteType (X ↘ S)] :
    LocallyOfFiniteType (X.asOver S).hom :=
  inferInstanceAs (LocallyOfFiniteType (X ↘ S))

/-- Viewing a scheme over a base preserves compactness of its underlying space. -/
instance compactSpace_asOver [CompactSpace X] : CompactSpace (X.asOver S).left :=
  inferInstanceAs (CompactSpace X)

end AlgebraicGeometry.Scheme
