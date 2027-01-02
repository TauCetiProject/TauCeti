/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.Lattice

/-!
# The length of an element carrying a weight to the dominant chamber

Let `P` be a finite reduced crystallographic root pairing over a partially ordered domain of
characteristic zero with `0 ≤ 1` and order compatible with addition. Fix a base `b`.
If `w ⬝ x` is dominant, the length of `w` counts the positive roots `β` at which
`⟨x, β^∨⟩ + ht(β^∨)` is negative
(`RootPairing.length_weylCoxeterSystem_eq_of_latticeDotAction_mem_dominantChamber`).
-/

public section

namespace RootPairing

open Set TauCeti

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] {b : P.Base}

/-- **If `w ⬝ x` is dominant, the length of `w` is the number of positive roots `β` with
`⟨x, β^∨⟩ + ht(β^∨) < 0`**, for a reduced root pairing. -/
theorem length_weylCoxeterSystem_eq_of_latticeDotAction_mem_dominantChamber [P.IsReduced]
    {w : P.weylGroup} {x : M} (hw : latticeDotAction P b w x ∈ dominantChamber P b) :
    (weylCoxeterSystem P b).length w =
      {i | b.IsPos i ∧ P.coroot' i x + (b.flip.height i : R) < 0}.ncard := by
  rw [length_weylCoxeterSystem_eq, inversions_eq_of_latticeDotAction_mem_dominantChamber hw]

end RootPairing
