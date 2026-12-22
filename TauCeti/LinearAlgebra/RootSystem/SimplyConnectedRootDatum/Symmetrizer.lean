/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer

/-!
# Symmetrizers of the rational root systems of Dynkin type

In type `Aₙ` all roots have the same length, so the constant family `1` is a symmetrizer of the
rational root system.

## Main results

* `TauCeti.DynkinType.isSymmetrizer_one_rationalRootSystem_A`: the constant family `1` is a
  symmetrizer of the rational root system of type `Aₙ`.
-/

public section

namespace TauCeti.DynkinType

/-- In the rational root system of type `Aₙ`, all roots have the same length, so the constant family
`1` is a symmetrizer. -/
theorem isSymmetrizer_one_rationalRootSystem_A (n : ℕ) (ht : (DynkinType.A n).Valid) :
    ((DynkinType.A n).rationalRootSystem ht).IsSymmetrizer fun _ ↦ 1 := by
  have h : ∀ i j, ((DynkinType.A n).simplyConnectedRootDatum ht).pairing i j =
      ((DynkinType.A n).simplyConnectedRootDatum ht).pairing j i := by
    dsimp only [DynkinType.rank, DynkinType.numRoots]
    rw [simplyConnectedRootDatum_A]
    exact pairing_typeASimplyConnectedRootDatum_comm
  refine RootPairing.isSymmetrizer_one_of_pairing_comm _ fun i j ↦ ?_
  rw [pairing_rationalRootSystem, pairing_rationalRootSystem, h]

end TauCeti.DynkinType
