/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.RepresentationTheory.Irreducible.RootsOfUnity

/-!
# Examples: the infinite field `𝔽₄(T)` splits the cyclic group of order `3`

A Check for ModularCharactersAndBlocks §2.3. At `p = 2` the cyclic group `C₃` has `e' = 3`, and
`k = 𝔽₄(T)` contains the primitive cube roots of unity of `𝔽₄`, so every simple representation of
`C₃` over `k` is a line with only scalar endomorphisms, although `k` is infinite
(`scalarSchur_ratFunc_galoisField_two_two`). The finite-field descent of §2.3 cannot be applied to
`k` itself; here the splitting comes from the diagonalizability of the generator over `k`
(`TauCeti.scalarSchur_of_hasEnoughRootsOfUnity`).

* `hasEnoughRootsOfUnity_galoisField_two_two`: `𝔽₄` contains a primitive cube root of unity, since
  its three units are cube roots of unity.
* `hasEnoughRootsOfUnity_ratFunc_galoisField_two_two`: so does `𝔽₄(T)`.
* `scalarSchur_ratFunc_galoisField_two_two`: `𝔽₄(T)` splits `C₃`.
-/

public section

open CategoryTheory

namespace TauCeti.Examples.CyclicThreeSplit

/-- The cyclic group of order `3`. -/
abbrev C₃ := Multiplicative (ZMod 3)

/-- `𝔽₄` contains a primitive cube root of unity: its three units are cube roots of unity. -/
theorem hasEnoughRootsOfUnity_galoisField_two_two : HasEnoughRootsOfUnity (GaloisField 2 2) 3 := by
  have hcard : Nat.card (GaloisField 2 2)ˣ = 3 := by
    rw [Nat.card_units, GaloisField.card 2 2 two_ne_zero]
    rfl
  refine HasEnoughRootsOfUnity.of_card_le (le_of_eq ?_)
  have htop : rootsOfUnity 3 (GaloisField 2 2) = ⊤ := by
    refine eq_top_iff.2 fun u _ ↦ (mem_rootsOfUnity 3 u).2 ?_
    rw [← hcard]
    exact pow_card_eq_one'
  rw [htop, Subgroup.card_top, hcard]

attribute [local instance] hasEnoughRootsOfUnity_galoisField_two_two in
/-- `𝔽₄(T)` contains a primitive cube root of unity, the image of one of `𝔽₄`. -/
theorem hasEnoughRootsOfUnity_ratFunc_galoisField_two_two :
    HasEnoughRootsOfUnity (RatFunc (GaloisField 2 2)) 3 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (GaloisField 2 2) 3
  exact ⟨⟨_, hζ.map_of_injective
    (algebraMap (GaloisField 2 2) (RatFunc (GaloisField 2 2))).injective⟩,
    rootsOfUnity.isCyclic _ 3⟩

attribute [local instance] hasEnoughRootsOfUnity_ratFunc_galoisField_two_two in
/-- **The infinite field `𝔽₄(T)` splits `C₃`**: every simple finite-dimensional representation of
`C₃` over `𝔽₄(T)` has a one-dimensional endomorphism space. -/
theorem scalarSchur_ratFunc_galoisField_two_two (V : FDRep (RatFunc (GaloisField 2 2)) C₃)
    [Simple V] : Module.finrank (RatFunc (GaloisField 2 2)) (V ⟶ V) = 1 :=
  scalarSchur_of_hasEnoughRootsOfUnity (m := 3) (fun g ↦ by
    rw [← orderOf_dvd_iff_pow_eq_one]
    simpa using orderOf_dvd_card (x := g)) V

end TauCeti.Examples.CyclicThreeSplit
