/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Dimension
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField

/-!
# Modifications do not raise dimension

A modification of integral schemes is birational, so its function fields are isomorphic, and the
dimension inequality for generically algebraic morphisms of finite type applies to it
(`AlgebraicGeometry.Scheme.Hom.coheight_le_coheight_apply_of_isAlgebraic`). Hence a modification of
an integral locally Noetherian scheme of dimension at most `d` has dimension at most `d`
(`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`). For instance a normal
modification of a two-dimensional regular local ring is a surface, to which Zariski's
domination by point blowups applies.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.coheight_le`: a point of the source of a modification
  has coheight at most that of its image.
* `TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`: the source of a modification
  has dimension at most that of the target.
-/

public section

open CategoryTheory Order

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A point of the source of a modification of integral schemes, with locally Noetherian target,
has coheight at most that of its image. -/
theorem coheight_le [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsModification f]
    (x : X) : coheight x ≤ coheight (f x) :=
  f.coheight_le_coheight_apply_of_isAlgebraic (isAlgebraic_functionField f) x

/-- **A modification does not raise dimension.** The source of a modification of integral schemes,
with locally Noetherian target, has dimension at most that of the target. -/
theorem topologicalKrullDim_le [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsModification f] : topologicalKrullDim X ≤ topologicalKrullDim Y :=
  f.topologicalKrullDim_le_of_isAlgebraic (isAlgebraic_functionField f)

end TauCeti.AlgebraicGeometry.IsModification
