/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed subschemes of locally Noetherian schemes

The closed subscheme `V(I)` cut out by ideal sheaf data `I` on a locally Noetherian scheme is
locally Noetherian, since its inclusion is a closed immersion, hence of finite type
(`LocallyOfFiniteType.isLocallyNoetherian`). Recording this as an instance lets statements about
cycles and orders of vanishing on `V(I)`, such as principal cycles of rational functions on the
reduced closure of a point, be written without a local `have`.
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A closed subscheme of a locally Noetherian scheme is locally Noetherian. -/
instance isLocallyNoetherian_subscheme {X : Scheme} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : IsLocallyNoetherian I.subscheme :=
  LocallyOfFiniteType.isLocallyNoetherian I.subschemeι

end AlgebraicGeometry.Scheme.IdealSheafData
