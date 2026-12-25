/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer

/-!
# Symmetrizers of the rational root systems of Dynkin type

In the simply-laced types `Aₙ`, `Dₙ`, `E₆`, `E₇` and `E₈` all roots have the same length, so the
constant family `1` is a symmetrizer of the rational root system.

## Main results

* `TauCeti.DynkinType.isSymmetrizer_one_rationalRootSystem`: the constant family `1` is a
  symmetrizer of the rational root system of a simply-laced type.
-/

public section

namespace TauCeti.DynkinType

/-- In the rational root system of a simply-laced type, all roots have the same length, so the
constant family `1` is a symmetrizer. -/
theorem isSymmetrizer_one_rationalRootSystem (t : DynkinType) (ht : t.Valid)
    (hs : t.IsSimplyLaced) : (t.rationalRootSystem ht).IsSymmetrizer fun _ ↦ 1 :=
  RootPairing.isSymmetrizer_one_of_pairing_comm _ fun i j ↦ by
    rw [pairing_rationalRootSystem, pairing_rationalRootSystem,
      t.pairing_simplyConnectedRootDatum_comm ht hs]

end TauCeti.DynkinType
