/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.ReflexField.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.SpecialPair

/-!
# Reflex fields and special pairs

The reflex field `E(T, h)` of a special pair of a pure Shimura datum `(G, X)` contains the reflex
field `E(G, X)`. It is the field over which the reciprocity law at the special point is stated.

A morphism of data shrinks the reflex field of a special pair as well.

See J. S. Milne, *Introduction to Shimura varieties*, §12, Definition 12.5 and Remark 12.3.
-/

public section

open CategoryTheory

namespace TauCeti.Shimura.PureDatum

variable {D E : PureDatum}

/-- The reflex field of a pure Shimura datum is contained in that of each of its special pairs. -/
theorem SpecialPair.reflexField_le (P : D.SpecialPair) : D.reflexField ≤ P.datum.reflexField :=
  P.inclusion.reflexField_le

/-- The reflex field of the image of a special pair under a morphism of data is contained in the
reflex field of the pair. -/
theorem SpecialPair.reflexField_map_le (P : D.SpecialPair) (f : D ⟶ E) :
    (P.map f).datum.reflexField ≤ P.datum.reflexField :=
  (P.mapTorus f).reflexField_le

end TauCeti.Shimura.PureDatum
