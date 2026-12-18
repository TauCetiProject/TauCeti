/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.RootString
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Structure constants of a simply laced type

In a simply laced Dynkin type the Cartan pairing of the pinned simply connected root datum is
symmetric, so two roots `α` and `β` whose sum is a root have Cartan pairing `-1`, and `β - α` is
not a root. The root string of `α` through `β` therefore starts at `β`, and Chevalley's theorem
gives the value `N_{α,β} = ±1` of the structure constant of the pinned Chevalley system.

## Main results

* `TauCeti.DynkinType.structureConstant_eq_one_or_eq_neg_one_of_isSimplyLaced`: `N_{α,β} = ±1`
  for roots `α` and `β` of a simply laced type whose sum is a root.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Theorem 4.2.1 for the structure constants.
-/

public section

namespace TauCeti.DynkinType

variable {t : DynkinType} {ht : t.Valid} {α β : Fin t.numRoots}

/-- **Structure constants of a simply laced type.** If `α + β` is a root of a simply laced type,
then `N_{α,β} = ±1`. -/
theorem structureConstant_eq_one_or_eq_neg_one_of_isSimplyLaced (hs : t.IsSimplyLaced)
    (h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∈
      Set.range (t.simplyConnectedRootDatum ht).root) :
    t.structureConstant ht α β = 1 ∨ t.structureConstant ht α β = -1 := by
  have hcomm := t.pairing_simplyConnectedRootDatum_comm ht hs
  obtain ⟨γ, hγ⟩ := id h
  have hbot : (t.simplyConnectedRootDatum ht).chainBotCoeff α β = 0 := by
    refine RootPairing.chainBotCoeff_eq_zero_iff.mpr (.inr ?_)
    rintro ⟨δ, hδ⟩
    -- If `β = α + δ` then `α` pairs to `1` with `β`, but it pairs to `-1` as `α + β` is a root.
    have h₁ := RootPairing.pairing_eq_one_of_root_eq_add hcomm (sub_eq_iff_eq_add'.mp hδ.symm)
    have h₂ := RootPairing.pairing_eq_neg_one_of_root_eq_add hcomm hγ
    omega
  simpa [hbot] using structureConstant_eq_natCast_or_eq_neg_natCast h

end TauCeti.DynkinType
