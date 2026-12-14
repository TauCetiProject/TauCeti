/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.AlmostPositive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# Almost-positive roots of the rational root system of a Dynkin type

The rational root system of a valid Dynkin type `t` has `t.rank + t.numRoots / 2` almost-positive
roots (`TauCeti.DynkinType.natCard_almostPosRoots_rationalBase`).
-/

public section

namespace TauCeti.DynkinType

/-- The rational root system of a valid Dynkin type `t` has `t.rank + t.numRoots / 2`
almost-positive roots. -/
theorem natCard_almostPosRoots_rationalBase (t : DynkinType) (ht : t.Valid) :
    Nat.card (t.rationalBase ht).almostPosRoots = t.rank + t.numRoots / 2 := by
  rw [RootPairing.Base.natCard_almostPosRoots_eq_card_support_add_div_two, ← Fintype.card_coe,
    Fintype.card_congr (t.simpleSupportEquiv ht).symm, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end TauCeti.DynkinType
