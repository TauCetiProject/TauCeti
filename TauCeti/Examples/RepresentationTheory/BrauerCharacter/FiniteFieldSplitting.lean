/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RepresentationTheory.BrauerCharacter.FiniteFieldSplitting

/-!
# Examples: finite fields with enough roots of unity split finite groups

Examples of `TauCeti.scalarSchur_of_finite_of_hasEnoughRootsOfUnity`.

* `C₅` at `p = 5`: `e' = 1`, so `𝔽₅` splits `C₅`: every simple representation of `C₅` over `𝔽₅`
  has a one-dimensional endomorphism space (`scalarSchur_zmod_five`).
* `C₃` at `p = 2`: every finite field of characteristic `2` containing a primitive cube root of
  unity, for instance `𝔽₄`, splits `C₃` (`scalarSchur_cyclicThree`). Against this, `𝔽₂` does not
  split `C₃` (`TauCeti.GroupAlgebraBlockExamples.not_scalarSchur_zmod_two_c₃`), so the root of
  unity cannot be dropped.
-/

public section

open CategoryTheory

namespace TauCeti.Examples.FiniteFieldSplitting

/-- The cyclic group of order `5`. -/
abbrev C₅ := Multiplicative (ZMod 5)

/-- The cyclic group of order `3`. -/
abbrev C₃ := Multiplicative (ZMod 3)

/-- `5` is prime. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **`𝔽₅` splits `C₅`**: with `e' = 1`, no root of unity beyond `1` is needed. -/
theorem scalarSchur_zmod_five :
    ∀ V : FDRep (ZMod 5) C₅, Simple V → Module.finrank (ZMod 5) (V ⟶ V) = 1 :=
  scalarSchur_of_finite_of_hasEnoughRootsOfUnity 5 (m := 1) fun g hg ↦ by
    -- `orderOf g` divides `5` and is coprime to it, so it is `1`.
    have h5 : orderOf g ∣ 5 := by simpa using orderOf_dvd_card (x := g)
    simp [Nat.Coprime.eq_one_of_dvd (Nat.coprime_comm.1 hg) h5]

/-- **A finite field of characteristic `2` with a primitive cube root of unity splits `C₃`**, for
instance `𝔽₄`. -/
theorem scalarSchur_cyclicThree {K : Type} [Field K] [Finite K] [CharP K 2]
    [HasEnoughRootsOfUnity K 3] :
    ∀ V : FDRep K C₃, Simple V → Module.finrank K (V ⟶ V) = 1 :=
  scalarSchur_of_finite_of_hasEnoughRootsOfUnity 2 (m := 3) fun g _ ↦ by
    simpa using orderOf_dvd_card (x := g)

end TauCeti.Examples.FiniteFieldSplitting
