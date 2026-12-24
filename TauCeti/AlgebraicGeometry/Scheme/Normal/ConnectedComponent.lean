/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk

/-!
# Connected components of normal schemes

The connected components of a locally Noetherian normal scheme are integral open subschemes, so
statements about locally Noetherian normal schemes that are local on the scheme reduce to integral
ones.

## Main results

* `TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegral_connectedComponentOpen`: connected
  components of locally Noetherian normal schemes are integral.
-/

public section

universe u

namespace TauCeti.AlgebraicGeometry.IsNormalScheme

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The connected components of a locally Noetherian normal scheme are integral. -/
instance isIntegral_connectedComponentOpen [IsLocallyNoetherian X] [IsNormalScheme X] (x : X) :
    IsIntegral (X.connectedComponentOpen x) := by
  have : IrreducibleSpace (X.connectedComponentOpen x) :=
    irreducibleSpace_of_connected_of_isDomain_stalk _ fun _ ↦ inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end TauCeti.AlgebraicGeometry.IsNormalScheme
