/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Leray
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import TauCeti.AlgebraicGeometry.Morphisms.Modification.Contraction

/-!
# First cohomology of the structure sheaf along modifications

Let `X` be a normal integral scheme and `g : Y ⟶ X` a modification from a reduced scheme. Then
`𝒪_X ≅ g_* 𝒪_Y` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so pullback
`H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is injective
(`TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`), by
`AlgebraicGeometry.Scheme.Hom.cohomologyPullback_unit_one_injective`. This is the monotonicity on
which Lipman's resolution of two-dimensional schemes rests: the first cohomology of the structure
sheaf can only grow along modifications with reduced source of a normal surface.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.cohomologyPullback_unit_one_injective`: pullback is
  injective on the first cohomology of the structure sheaf along a modification with reduced
  source of a normal integral scheme.

## References

* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **The first cohomology of the structure sheaf grows along modifications of a normal integral
scheme.** If `X` is a normal integral scheme and `g : Y ⟶ X` is a modification from a reduced
scheme, then `𝒪_X ≅ g_* 𝒪_Y` (`TauCeti.AlgebraicGeometry.IsModification.isContraction`), so
pullback `H¹(X, 𝒪_X) ⟶ H¹(Y, g^* 𝒪_X) ≅ H¹(Y, 𝒪_Y)` is injective. -/
theorem cohomologyPullback_unit_one_injective [IsReduced Y] [IsIntegral X] [IsNormalScheme X]
    (g : Y ⟶ X) [IsModification g] :
    Function.Injective (g.cohomologyPullback (SheafOfModules.unit X.ringCatSheaf) 1) :=
  have := isContraction g
  g.cohomologyPullback_unit_one_injective fun _ ↦ inferInstance

end TauCeti.AlgebraicGeometry.IsModification
