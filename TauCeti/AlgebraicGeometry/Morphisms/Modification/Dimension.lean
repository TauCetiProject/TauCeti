/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Dimension
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField

/-!
# Modifications do not raise dimension

A modification from a reduced scheme to an integral scheme is birational, so its source is
integral and its function fields are isomorphic, and the dimension inequality for generically
algebraic morphisms of finite type applies to it
(`AlgebraicGeometry.Scheme.Hom.coheight_le_coheight_apply_of_isAlgebraic`). Hence a modification
from a reduced scheme to an integral locally Noetherian scheme of dimension at most `d` has
dimension at most `d` (`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`). For
instance a normal modification of a two-dimensional regular local ring is a surface, to which
Zariski's domination by point blowups applies.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`: the source of a modification
  has dimension at most that of the target.
-/

public section

open CategoryTheory Order

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **A modification does not raise dimension.** The source of a modification from a reduced
scheme to an integral locally Noetherian scheme has dimension at most that of the target. -/
theorem topologicalKrullDim_le [IsReduced X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsModification f] : topologicalKrullDim X ≤ topologicalKrullDim Y :=
  have := Scheme.Birational.irreducibleSpace (birational f)
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  f.topologicalKrullDim_le_of_isAlgebraic f.isAlgebraic_functionField_of_isIso

end TauCeti.AlgebraicGeometry.IsModification
